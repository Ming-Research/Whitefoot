module

public import Whitefoot.StateProof.Header.SavedInput

/-!
# Places kept by one write [REF-1, STATE-3]

A write changes one part of a version. Every value above another place keeps its
kind, so a location that named the place names it still, whatever is at the place.
A write above the place ends the reference, and is left out by `beside`.
-/

@[expose] public section


namespace Kernel.StateProof

open HeaderPlaces NamedPlaces

variable {q r : Path}

namespace SavedInput

variable {σ : StateSetting} {projection : Option String} {base : Option Place} {parent : Option Held}
  {p z : Place}

theorem lands_unique (h : LandsFrom projection base parent p q) (h' : LandsFrom projection base parent z q) :
    p = z := by
  cases projection with
  | none =>
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨c, hc, rfl⟩ := h'
    obtain rfl := Option.some.inj (hb.symm.trans hc)
    rfl
  | some _ =>
    obtain ⟨b, es, ks, i, e, tail_, hp, he, rfl, rfl⟩ := h
    obtain ⟨b', es', ks', i', e', tail', hp', he', eq, rfl⟩ := h'
    obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (hp.symm.trans hp'))
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    obtain rfl := Option.some.inj (he.symm.trans he')
    rfl

/-- A path below another leads to a place below the other's. -/
theorem lands_below {s : Path} (h : LandsFrom projection base parent p q)
    (h' : LandsFrom projection base parent z (q ++ s)) : p.covers z = true ∧ (p = z → s = []) := by
  have same := lands_unique (h.append s) h'
  subst same
  refine ⟨covers_append p s, fun eq => ?_⟩
  have len := congrArg (fun a : Place => a.path.length) eq
  simp only [List.length_append] at len
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem landsFrom_of {S : State σ} {memo : List (String × Option Held)} {p0 : Place} {root : String}
    (h : Writes.Lands S memo p0 root p q) :
    LandsFrom (S.projectionOf root) (some p0) ((S.projectionOf root).bind (contentIn memo)) p q := by
  unfold Writes.Lands at h
  cases proj : S.projectionOf root with
  | none =>
    rw [proj] at h
    exact ⟨p0, rfl, h⟩
  | some c =>
    rw [proj] at h
    exact h

variable {locs : List HeaderLoc} {root : String} {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}

/-- The names pass to a written version where the write is not above any of the
places. It may be at one of them and leave nothing there. -/
theorem NamesHeld.put_above {old new x : Option Held}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs) (before : ownedOf old ∈ cs)
    (wrote : Writes.Written q x old new) (whole : (ownedOf new).isSome = true)
    (off : ∀ z ∈ heldPlaces g, ∀ u, LandsFrom projection base parent z u → q <+: u → q = u) :
    NamesHeld σ locs root projection base parent ty refTy g (ownedOf new :: cs) := by
  refine n.add (fun _ _ => whole) fun z hz u way r i s eq k each => ?_
  rcases wrote with ⟨nil, _⟩ | ⟨a, b, _, rfl, rfl, set⟩
  · subst nil
    have none_ := off z hz u way List.nil_prefix
    rw [← none_] at eq
    exact absurd eq.symm (by simp)
  · exact (kinds_set set (off z hz u way) eq).trans (each _ before)

/-- The version after a write is one more content with the same witnesses. -/
theorem NamesHeld.put {old new h : Option Held}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs) (before : ownedOf old ∈ cs)
    (lands : LandsFrom projection base parent p q) (wrote : Writes.Written q h old new)
    (beside : ∀ z ∈ heldPlaces g, p.covers z = true → p = z ∧ (ownedOf h).isSome = true) :
    NamesHeld σ locs root projection base parent ty refTy g (ownedOf new :: cs) := by
  have off : ∀ z ∈ heldPlaces g, ∀ u, LandsFrom projection base parent z u → q <+: u →
      q = u ∧ (ownedOf h).isSome = true := by
    rintro z hz _ way ⟨s, rfl⟩
    obtain ⟨over, whole⟩ := lands_below lands way
    obtain ⟨same, some_⟩ := beside z hz over
    exact ⟨by rw [whole same, List.append_nil], some_⟩
  by_cases empty : heldPlaces g = []
  · intro z hz
    rw [empty] at hz
    cases hz
  · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨_, _, _, _, _, _, _, _, _, path, _⟩ := n z hz
    refine n.put_above before wrote ?_ fun z hz u way pre => (off z hz u way pre).1
    rcases wrote with ⟨nil, whole⟩ | ⟨_, _, _, _, now, _⟩
    · subst nil
      rw [whole]
      exact (off z hz _ (versionPath_lands path) List.nil_prefix).2
    · rw [now]
      rfl

end SavedInput
end Kernel.StateProof
