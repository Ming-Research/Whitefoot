import Whitefoot.DescribeProof.SavedPlaces.Slots
import Whitefoot.StateProof.Header.Written

/-!
# Places of a reference taken below a selected target [REF-1]

The path below the selected place is shared by the store and the
version. The location may already be below an earlier run or a
loop summary. Neither requires looking up its binding again.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.HeaderPlaces StateProof.NamedPlaces StateProof.SavedInput

variable {σ : StateSetting} {S : State σ} {v : SValuation} {a : ArrivalAt σ}

/-- Convert a successful walk to the test used for an ordinary
location. A final vacant field is permitted by the walk itself, so
presence is supplied separately. -/
theorem walk_named {idx : String → Option Int} {path : SPath} {w : Owned} {ty el : σ.Ty} {q : Path}
    (walk : walkPath σ idx w ty path = some (q, el)) (clear : w.unmapped q = true)
    (present : (w.at? q).isSome = true) :
    (q, el) ∈ wildParts σ false (some w) ty path ∧ Stands (some w) q := by
  have stands : Stands (some w) q := stands_of_present (fun _ eq => by cases eq; exact clear) present
  refine ⟨tags_wildParts (walkPath_tags path w ty walk) _ _ rfl ?_, stands⟩
  rintro r i ⟨s, eq⟩
  exact stands r i s (eq.symm.trans (List.append_assoc r [i] s))

/-- The parent value already carries the witnesses for its held
places. Select one of them and extend it in both contents. -/
theorem NamedReference.part (laws : StateLaws σ) (wf : S.WellFormed = true)
    (cover : CoversUnder σ S a v) {x y : String} (hx : S.has x = true) (hy : S.has y = true)
    {u t : RefTarget} {g : Held} {old : State σ} {way rest : SPath}
    (only : (S.targetsOf S.nodes.length y).filter (RefTarget.selected v (evalAll σ v S)) = [u])
    (ht : t ∈ S.targetsOf S.nodes.length x) (part : old.partTarget y way u = some t)
    (named : NamedReference S v a y u.root g (S.locationsOf u y))
    {p : Place} (mem : p ∈ heldPlaces g)
    (step : match (generalizing := false) g with
      | .range .. => ∃ i, way = .index i :: rest
      | _ => way = rest)
    {r : Path} {e : σ.Ty} (type : (S.tyOf x).bind σ.referent = some e) (keys : List Place)
    (walk : ∀ ev, S.rootVer u.root = some ev → ∀ q el,
      LandsFrom (S.projectionOf u.root) (v.place u.root)
        ((S.projectionOf u.root).bind (contentIn (evalAll σ v S))) p q →
      placeType σ (S.tyOf y) g = some el →
      Below σ (S.projectionOf u.root) q el rest r e
        [contentValue (evalAll σ v S) ev, ownedOf (rootContent S a u.root)]) :
    NamedReference S v a x t.root (.ref (p.below r) keys) (S.locationsOf t x) := by
  have root : t.root = u.root := by
    unfold State.partTarget at part
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 part
    split <;> rfl
  obtain ⟨ev, ver, names⟩ := named
  rw [root]
  refine ⟨ev, ver, names.child (way := way) (rest := rest) ?_ mem step (capture_apart laws cover ver) type (walk ev ver)⟩
  exact fun _ hd eq => part_location wf hx hy only ht part hd eq

end Kernel.DescribeProof.SavedPlaces
