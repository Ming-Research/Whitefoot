module

public import Whitefoot.StateProof.Header.NamedPlaces
public import Whitefoot.StateProof.Header.SavedNames

/-! # Common locations of a held value at a header [REF-1, STATE-5]

The location of an incoming target is fixed by the header summary.
Its paths in the given contents are compared before an arrival is chosen.
-/

@[expose] public section

namespace Kernel.StateProof.SavedInput

open HeaderSummary NamedPlaces

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {r : String} {ls : List HeaderLoc} {l : HeaderLoc}

/-- Each value of the root above a place of `h` is strictly above every place of `g`. -/
def Under (projection : Option String) (base : Option Place) (parent : Option Held) (h g : Held) : Prop :=
  ∀ z ∈ heldPlaces h, ∀ q, LandsFrom projection base parent z q → ∀ r i tail_, q = r ++ i :: tail_ →
    ∀ d, LandsFrom projection base parent d r → ∀ c ∈ heldPlaces g, d.covers c = true ∧ d ≠ c

/-- The cover judgment of the input covers the very location selected at the
header, unless that is the number of a parameter's entries. -/
theorem takes_location (describes : h.describesInput I = true)
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) {ver : String} (hv : I.rootVer r = some ver)
    {d : HeaderLoc} (hd : d ∈ I.allLocations ver) (root : d.root = l.root) (ordinary : l.numbered = false) :
    l.takesIn d = true := by
  have check := List.all_eq_true.1 describes (r, ls) hr
  dsimp only at check
  rw [hv, Option.any_some, Bool.and_eq_true] at check
  have each := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 check.2 d hd)).2 l hl
  simpa [root, ordinary] using each

/-- The type at a held place is the element type for a run and the
referent type for a single place. -/
def placeType (σ : StateSetting) (refTy : Option σ.Ty) (g : Held) : Option σ.Ty :=
  match g with
  | .range .. => (refTy.bind σ.referent).bind σ.element
  | _ => refTy.bind σ.referent

/-- Each place held has one location, one path and one sequence of steps
below a prefix in all the given contents. The path is a list of values that are
there and of one kind in each content (`HasKinds`), and then steps that read no
value (`StepsAlong`), so the place may be a vacant slot or the entry of a key the map
does not store. A projected root uses the slots
of its entry capture. No intermediate reference has to be live here. -/
def NamesHeld (σ : StateSetting) (locs : List HeaderLoc) (root : String) (projection : Option String)
    (base : Option Place) (parent : Option Held) (ty refTy : Option σ.Ty) (g : Held)
    (contents : List (Option Owned)) : Prop :=
  ∀ p ∈ heldPlaces g, ∃ d ∈ locs, d.root = root ∧
    d.mode.isSome = (match g with | .range .. => true | _ => false) ∧
    ∃ ks s T t el, RangeSource.versionPath ⟨root, "", projection, []⟩ base parent p = some (ks.path ++ s) ∧
      ty = some t ∧ placeType σ refTy g = some el ∧ StepsAlong σ d projection.isSome t T el ks s ∧
      ∀ c ∈ contents, c.isSome = true ∧ HasKinds c ks

variable {locs : List HeaderLoc} {root : String} {projection : Option String} {base : Option Place}
  {parent : Option Held} {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}

/-- Copies and joins may add alternatives, and only some of the contents
may still be needed. Both operations preserve the witnesses. -/
theorem NamesHeld.weaken {more : List HeaderLoc} {ds : List (Option Owned)}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (inc : locs ⊆ more) (sub : ds ⊆ cs) :
    NamesHeld σ more root projection base parent ty refTy g ds := by
  intro p hp
  obtain ⟨d, hd, e, mode, ks, s, T, t, el, path, ht, he, steps, all⟩ := n p hp
  exact ⟨d, inc hd, e, mode, ks, s, T, t, el, path, ht, he, steps, fun c hc => all c (sub hc)⟩

/-- One more content names the places where it has each kind that all the others
have above them. Nothing is asked of the places themselves. -/
theorem NamesHeld.add (n : NamesHeld σ locs root projection base parent ty refTy g cs) {y : Option Owned}
    (whole : ∀ p ∈ heldPlaces g, y.isSome = true)
    (same : ∀ p ∈ heldPlaces g, ∀ q, LandsFrom projection base parent p q → ∀ r i s, q = r ++ i :: s →
      ∀ k, (∀ c ∈ cs, kindAt c r = some k) → kindAt y r = some k) :
    NamesHeld σ locs root projection base parent ty refTy g (y :: cs) := by
  intro p hp
  obtain ⟨d, hd, e, mode, ks, s, T, t, el, path, ht, he, steps, all⟩ := n p hp
  refine ⟨d, hd, e, mode, ks, s, T, t, el, path, ht, he, steps, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with eq | old
  · rw [eq]
    refine ⟨whole p hp, fun r k i rest split => ?_⟩
    refine same p hp _ (versionPath_lands path) (KindPath.path r) i (KindPath.path rest ++ s) ?_ k fun c hc =>
      (all c hc).2 r k i rest split
    rw [split]
    simp [KindPath.path]
  · exact all c old

/-- A range parameter is viewed through the elements of its entry capture.
Only these elements, in order, occur in the version of the root. -/
def storeView (projection : Option String) (base : Option Place) (parent : Option Held) (s : Store) :
    Option Owned :=
  match projection with
  | none => base.bind (ownedAt s)
  | some _ => parent.bind (captureContents s)

theorem landed_content {p : Place} {q : Path} (lands : LandsFrom projection base parent p q) (s : Store) :
    (storeView projection base parent s).bind (·.at? q) = ownedAt s p := by
  cases projection with
  | none =>
    obtain ⟨a, rfl, rfl⟩ := lands
    exact (ownedAt_suffix s a q).symm
  | some c =>
    obtain ⟨b, es, ks, i, e, rest, rfl, he, rfl, rfl⟩ := lands
    change (projectRange s es).at? ([i] ++ rest) = _
    rw [rel_at?_append, projectRange_get, he, ownedAt_suffix]
    rfl

/-- A write looks only at locations of its own root. Its source may
have other alternatives, including ones from a join. -/
theorem NamesHeld.within (laws : StateLaws σ) (ref : String) {c : Option Owned}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs) (hc : c ∈ cs) :
    (⟨root, ref, projection, locs.filter (·.root == root)⟩ : RangeSource).within σ base parent
      (some g) refTy ty c = true := by
  unfold RangeSource.within
  rw [Bool.or_eq_true]
  right
  rw [Option.any_some]
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨d, hd, dr, mode, ks, q, T, t, el, path, ht, he, steps, all⟩ := n p hp
  obtain ⟨whole, has⟩ := all c hc
  obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 whole
  refine List.any_eq_true.2 ⟨d, List.mem_filter.2 ⟨hd, beq_iff_eq.2 dr⟩,
    Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 mode, ?_⟩⟩
  let src : RangeSource := ⟨root, ref, projection, locs.filter (·.root == root)⟩
  have addr : src.versionPath base parent p = some (ks.path ++ q) := path
  change src.placed σ d base parent ty (some w) (placeType σ refTy g) p = true
  unfold RangeSource.placed
  rw [addr, ht, he]
  exact steps.names laws has

/-- A projected root's entry capture has disjoint elements, as given by
`versionOf_apart`. There is no condition on an ordinary root. -/
def Apart (projection : Option String) (parent : Option Held) : Prop :=
  ∀ c, projection = some c → ∀ b es ks, parent = some (.range b es ks) → placesApart es = true

/-- Recover the computed path from a decomposition of the physical place.
Disjointness makes the slot unique even for a place far below the element. -/
theorem path_of_lands {src : RangeSource} {p : Place} {q : Path}
    (apart : Apart src.projection parent) (lands : LandsFrom src.projection base parent p q) :
    src.versionPath base parent p = some q := by
  cases hp : src.projection with
  | none =>
    rw [hp] at lands
    obtain ⟨a, rfl, rfl⟩ := lands
    exact versionPath_plain hp _ _ _
  | some c =>
    rw [hp] at lands
    obtain ⟨a, elems, sel, i, e, rest, rfl, he, rfl, rfl⟩ := lands
    have ha := apart c hp a elems sel rfl
    let z : Place := ⟨e.root, e.path ++ rest⟩
    have covers : e.covers z = true := covers_append e rest
    have found : elems.find? (fun f => f.covers z) = some e := by
      cases hf : elems.find? (fun f => f.covers z) with
      | none => exact absurd covers (List.find?_eq_none.1 hf e (List.mem_of_getElem? he))
      | some f =>
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some hf)
        have eq := placesApart_index ha hj he (by simpa using List.find?_some hf) covers
        rw [eq, he] at hj
        exact hj.symm
    change src.versionPath base (some (.range a elems sel)) z = some (i :: rest)
    unfold RangeSource.versionPath
    rw [hp]
    simp [found, idxOf_nodup (placesApart_nodup ha) he, show z.path = e.path ++ rest from rfl]

end Kernel.StateProof.SavedInput
