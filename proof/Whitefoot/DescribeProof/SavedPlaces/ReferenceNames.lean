module

public import Whitefoot.DescribeProof.SavedPlaces.StoreView
public import Whitefoot.DescribeProof.Returns.PassedLocations

/-! # What names the places a reference holds [REF-1, STATE-5] -/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.SavedInput

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}
  {r ev : String} {t : RefTarget} {g : Held}

/-- The two contents of the target's root that a live reference needs.
The reference's own version supplies the locations, including steps
inherited from parents that no binding holds any longer. -/
def NamedReference (S : State σ) (v : SValuation) (a : ArrivalAt σ)
    (x root : String) (g : Held) (locs : List HeaderLoc) : Prop :=
  let memo := evalAll σ v S
  let proj := S.projectionOf root
  ∃ ev, S.rootVer root = some ev ∧
    NamesHeld σ locs root proj (v.place root) (proj.bind (contentIn memo))
      (S.tyOf ev) (S.tyOf x) g [contentValue memo ev, ownedOf (rootContent S a root)]

/-- `Under` in the view a state has of a root. -/
def SourceUnder (S : State σ) (v : SValuation) (root : String) (h g : Held) : Prop :=
  Under (S.projectionOf root) (v.place root) ((S.projectionOf root).bind (contentIn (evalAll σ v S))) h g

/-- What a target records of its source, beside the names of the reference `g` itself: the
values above one of the places of `g` are above all of them, and where the target is a part
of another reference `y`, the locations of `y` name each place `y` holds. It does not say
that a binding holds `y`, nor that `y` is valid. -/
def Sourced (S : State σ) (v : SValuation) (a : ArrivalAt σ) (t : RefTarget) (g : Held) : Prop :=
  SourceUnder S v t.root g g ∧ ∀ y below, t.capture = .element y below →
    ∃ h, S.has y = true ∧ contentIn (evalAll σ v S) y = some h ∧ (∃ c, c ∈ heldPlaces g) ∧
      SourceUnder S v t.root h g ∧ NamedReference S v a y t.root h (S.locationsOf t y)

/-- The names of a reference at its selected target, and of that target's source. -/
def NamedTarget (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) (t : RefTarget) (g : Held) : Prop :=
  NamedReference S v a x t.root g (S.locationsOf t x) ∧ Sourced S v a t g

/-- A length of selected entries is named by its own place in a map's table. So is one below
a cover, which no write goes through either. An ordinary target uses the version and the
source witnesses above. -/
def NamedCase (S : State σ) (v : SValuation) (a : ArrivalAt σ) (x : String) (t : RefTarget) (g : Held) : Prop :=
  NamedTarget S v a x t g ∨
    t.writable = false ∧ t.capture ≠ .plain ∧ (S.tyOf x).bind σ.referent = some (σ.int 64 false) ∧
      ∃ word : EntriesWord, g = word.held ∧ word.count < 2 ^ 64

/-- At the call an argument's target is read against the root's version then. A separate
length word has no place in the map's entry table. -/
theorem NamedCase.within (named : NamedCase S v a (S.canon r) t g) (laws : StateLaws σ)
    (canon : S.canon (S.canon r) = S.canon r)
    (read : contentIn (evalAll σ v S) (S.canon r) = some g)
    (noLength : ∀ word : EntriesWord, contentIn (evalAll σ v S) (S.canon r) ≠ some word.held)
    (version : S.rootVer t.root = some ev) :
    Returns.SourceWithin S v (S.writeSource (S.locationsOf t) t.root (S.canon r)) ev := by
  obtain ⟨⟨ver, found, names⟩, _⟩ := named.resolve_right
    fun ⟨_, _, _, word, same, _⟩ => noLength word (read.trans (congrArg some same))
  rw [Option.some.inj (found.symm.trans version)] at names
  unfold Returns.SourceWithin
  dsimp only [State.writeSource, State.rangeSource]
  rw [canon, read]
  exact names.within laws (S.canon r) List.mem_cons_self

end Kernel.DescribeProof.SavedPlaces
