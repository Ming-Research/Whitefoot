module

public import Whitefoot.StateCode
public import Whitefoot.StateSource

/-!
# Where a loop's header says a rebound reference may refer (part L8)

For each reference the loop rebinds, ownership describes each possible root
by a static shape or a cover below a known prefix [REF-1]. The symbolic state
keeps a parameter's own entry count separately when the reference can name
it, since the root's version holds the entries alone. Both that location and
the cover can match the same ownership description (`HeaderPaths.Matches`).
This file joins locations from a state's reference values. The rounds that
settle a function's headers are in `StateSourceCode.lean`.
-/

@[expose] public section


namespace Kernel

/-- The longest common prefix of two shapes. -/
def commonShape : List ShapeStep → List ShapeStep → List ShapeStep
  | a :: as, b :: bs => if a == b then a :: commonShape as bs else []
  | _, _ => []

/-- The cover of two locations of a root: every place at or below the longest
common prefix. It keeps whether either may be a length of selected entries. -/
def HeaderLoc.join (d l : HeaderLoc) : HeaderLoc :=
  { d with steps := commonShape d.steps l.steps, cover := true, lengths := d.mayLength || l.mayLength,
           number := false }

/-- Join one location to a holder's: the first of a root is its location, a
location of the same static shape keeps that shape, and any other gives every
place at or below the longest common prefix, which can then only shorten. A
description's unknown tail absorbs what the location has below its own
[REF-1]. The number of the entries a parameter refers to is no place of the
root's version. Where it is joined with another location it stays beside their
cover, which has every place REF-1 gives the root. -/
def joinLoc (ls : List HeaderLoc) (l : HeaderLoc) : List HeaderLoc :=
  let same := ls.filter (·.root == l.root)
  if same.isEmpty then ls ++ [{ l with suffix := [] }]
  else if !l.numbered && same.all (·.numbered) then ls ++ same.map (·.join l)
  else ls.map (fun d =>
      if d.root != l.root || d.numbered || (!d.cover && !l.cover && d.steps == l.steps) then d else d.join l) ++
    if l.numbered && !same.any (·.numbered) then [{ l with suffix := [] }] else []

/-- What a join gives: a location the holder had, the one joined, or the cover of
one it had with that. -/
theorem joinLoc_from {ls : List HeaderLoc} {l d : HeaderLoc} (hd : d ∈ joinLoc ls l) :
    d ∈ ls ∨ d = { l with suffix := [] } ∨ ∃ t ∈ ls, d = t.join l := by
  unfold joinLoc at hd
  dsimp only at hd
  split at hd
  · rcases List.mem_append.1 hd with old | new
    · exact .inl old
    · exact .inr (.inl (List.mem_singleton.1 new))
  · split at hd
    · rcases List.mem_append.1 hd with old | new
      · exact .inl old
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 new
        exact .inr (.inr ⟨t, (List.mem_filter.1 ht).1, rfl⟩)
    · rcases List.mem_append.1 hd with old | new
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 old
        split
        · exact .inl ht
        · exact .inr (.inr ⟨t, ht, rfl⟩)
      · split at new
        · exact .inr (.inl (List.mem_singleton.1 new))
        · cases new

/-- The locations of a reference value of the state. -/
def State.locations {σ : StateSetting} (st : State σ) (known : String → Option HeaderLoc) (x : String) :
    List HeaderLoc :=
  (st.locationsIn (fun _ => true) (fun t _ => t.choice.bind known) (st.nodes.length + 1) x []).1

/-- The location a header gives one of its choices. -/
def HeaderInfo.locOf (h : HeaderInfo) (choice : String) : Option HeaderLoc :=
  h.summaries.findSome? fun (r, ls) => ls.find? fun l => h.choiceName r l.root l.numbered == choice

end Kernel
