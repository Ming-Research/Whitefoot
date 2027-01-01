module

public import Whitefoot.StateProof.Header.NamedOverlay
public import Whitefoot.StateProof.Header.SavedEntries
public import Whitefoot.StateProof.Header.Present

/-! # A saved map selection on a partial back edge [STATE-5]

The aggregate path ends at the sparse table. No particular key need
be stored, and the incoming and stored tables can have different keys.
-/

@[expose] public section

namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces

variable {σ : StateSetting} {q : Path} {y x : Owned}

/-- The map parent, including its tag, at the actual path of the capture. -/
def MapParent (y : Owned) (q : Path) : Prop :=
  ∃ hp ps, y.at? q = some (.agg hp 0 ps) ∧ Layout.slots < ps.length

theorem NamedMap.parent {l : HeaderLoc} {pj : Bool} {ty el : σ.Ty} {T : SPath}
    (n : NamedMap σ l pj y ty T el q) (tag : (y.at? q).bind Owned.tag? = some 0) :
    MapParent y q := by
  obtain ⟨s, slots⟩ := n.slots
  rw [rel_at?_append] at slots
  obtain ⟨w, hw, child⟩ := Option.bind_eq_some_iff.1 slots
  rw [hw, Option.bind_some] at tag
  cases w <;> simp [Owned.tag?] at tag
  case agg hp t ps =>
    subst t
    refine ⟨hp, ps, hw, ?_⟩
    rw [at_part] at child
    cases get : ps.get? Layout.slots with
    | none => rw [get] at child; cases child
    | some u => exact get?_lt ps _ u get

private theorem MapParent.stands (h : MapParent y q) (st : Stands (some y) q) :
    Stands (some y) (q ++ [Layout.slots]) := by
  obtain ⟨hp, ps, atMap, lt⟩ := h
  apply Stands.join st
  rw [Option.bind_some, atMap]
  intro r i s eq
  exact (Reaches.one (hp := hp) (t := 0) lt) r i ⟨s, by rw [eq, List.append_assoc]; rfl⟩

private theorem MapParent.tags (a : MapParent y q) (b : MapParent x q)
    (same : TagsKept (some y) (some x) q) :
    TagsKept (some y) (some x) (q ++ [Layout.slots]) := by
  intro r i s eq
  by_cases last : s = []
  · subst s
    obtain ⟨rfl, _⟩ := List.append_inj' eq rfl
    obtain ⟨_, _, hy, _⟩ := a
    obtain ⟨_, _, hx, _⟩ := b
    rw [Option.bind_some, Option.bind_some, hy, hx]
    rfl
  obtain ⟨u, j, rfl⟩ := snoc_of_ne last
  have split : q ++ [Layout.slots] = (r ++ i :: u) ++ [j] := by rw [List.append_assoc]; exact eq
  exact same r i u (List.append_inj' split rfl).1

private theorem keyed_overlay {N R : PlaceSet} {o z : Owned}
    (closed : ∀ r s, N r → N (r ++ s))
    (ends : DiffersAt N R o y) (laid : DiffersAt N R o z) (takes : AggregateTakes N z x)
    (st : Stands (some z) q) (hy : ∃ s, y.at? q = some (.keyed s))
    (hx : ∃ s, x.at? q = some (.keyed s)) : ∃ s, z.at? q = some (.keyed s) := by
  by_cases listed : N (tagsTo (some o) q)
  · have here : N (tagsTo (some z) q) := by
      rcases laid.listed_or_tags closed q with pair | eq
      · exact pair.2
      rwa [← eq]
    have reach : Reaches z q := by
      rintro r i ⟨s, eq⟩
      exact st r i s (eq.symm.trans (List.append_assoc r [i] s))
    obtain ⟨s, hs⟩ := hx
    exact ⟨s, (takes q here reach (HasAbove.of_value hs)).trans hs⟩
  exact (laid.map_at closed q listed).1 ((ends.map_at closed q listed).2 hy)

theorem NamedMap.overlay (laws : StateLaws σ) {cs : List ChangedPlace}
    {l : HeaderLoc} {pj : Bool} {ty el : σ.Ty} {T : SPath} {o : Owned}
    (ok : cs.any ChangedPlace.everyValue = false)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y)
    (same : TagsKept (some y) (some x) q) (ny : NamedMap σ l pj y ty T el q)
    (nx : NamedMap σ l pj x ty T el q) (a : MapParent y q) (b : MapParent x q) :
    NamedMap σ l pj (headerOverlay σ pj o x ty cs) ty T el q ∧
      TagsFrom (some y) (some x) (some (headerOverlay σ pj o x ty cs)) q := by
  obtain ⟨takes, roomy⟩ := overlay_aggregate laws ok pj o x ty
  have laid := overlay_differs pj o x ty cs
  obtain ⟨st, tags⟩ := path_overlay q ends laid takes roomy same.grows ny.stands nx.stands
  have table := (path_overlay _ ends laid takes roomy (a.tags b same).grows
    (a.stands ny.stands) (b.stands nx.stands)).1
  obtain ⟨m, first, typed⟩ := ny.along
  obtain ⟨u, second, _⟩ := nx.along
  have eq : m = u := steps_type (wildParts_steps _ _ _ _ _ first) (wildParts_steps _ _ _ _ _ second)
  subst u
  exact ⟨⟨ny.run, st, ⟨m, wild_mixed _ tags st first second, typed⟩,
    keyed_overlay (named_closed cs pj ty) ends laid takes table ny.slots nx.slots⟩, tags⟩

end Kernel.StateProof.NamedPlaces

namespace Kernel.StateProof.SavedInput

open HeaderPlaces NamedPlaces HeaderSummary

/-- Retain the incoming target and the actual map path when the header
overlays part of a shared root. The store remains the second witness. -/
theorem NamesSelection.backedge {σ : StateSetting} {E I : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} {a : ArrivalAt σ} {v : SValuation} {old now ver : String}
    {t : RefTarget} {base : Option Place} {parent : Option Held} {p : Place}
    {ty el : σ.Ty} {y x : Owned}
    (n : NamesSelection I t ver base parent (some ty) p el [some y, some x])
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart t.root = true)
    (first : E.rootVer t.root = some old) (last : I.rootVer t.root = some now)
    (typed : E.tyOf old = some ty) (finish : contentValue (evalAll σ v I) now = some y)
    (projection : E.projectionOf t.root = t.projection)
    (parents : ∀ q, LandsFrom t.projection base parent p q →
      (y.at? q).bind Owned.tag? = some 0 ∧ (x.at? q).bind Owned.tag? = some 0) :
    ∃ o, contentValue (evalAll σ v E) old = some o ∧
      NamesSelection I t ver base parent (some ty) p el
        [some (headerOverlay σ t.projection.isSome o x ty (h.placesOf t.root)), some x] := by
  obtain ⟨o, start⟩ := backedge_present laws wf wi kept next part first last typed finish
  have ok := (backedge_listed kept next part first last).1
  have ends := backedge_differs laws wf wi formed kept next cover part first last typed start finish
  rw [projection] at ends
  obtain ⟨d, mem, root, q, T, bt, path, ht, tags, all⟩ := n
  cases ht
  obtain ⟨_, left, ny⟩ := all (some y) List.mem_cons_self
  obtain ⟨_, right, nx⟩ := all (some x) (List.mem_cons_of_mem _ List.mem_cons_self)
  cases left
  cases right
  have same := tags _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hy, hx⟩ := parents q (versionPath_lands path)
  obtain ⟨named, from_⟩ := NamedMap.overlay laws ok ends same ny nx (ny.parent hy) (nx.parent hx)
  refine ⟨o, start, d, mem, root, q, T, ty, path, rfl, ?_, ?_⟩
  · refine (tags.mono (List.subset_cons_self _ _)).cons List.mem_cons_self ?_
    exact from_.agree same.symm (.refl _ _)
  intro c hc
  rcases List.mem_cons.1 hc with eq | rest
  · exact ⟨_, eq, named⟩
  · exact all c (List.mem_cons_of_mem _ rest)

/-- Use the computed partial version for every entry of the captured range.
The summary variable and the root that holds the map can be different. -/
theorem NamesSelection.backedge_placed {σ : StateSetting} {E I : State σ} {h : HeaderInfo}
    {nexts : List (State σ)} {a : ArrivalAt σ} {v : SValuation} {old now ver : String}
    {t : RefTarget} {base : Option Place} {parent : Option Held} {p : Place}
    {ty el : σ.Ty} {y x : Owned}
    (n : NamesSelection I t ver base parent (some ty) p el [some y, some x])
    (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (kept : h.keptByNexts E nexts = true)
    (next : I ∈ nexts) (cover : CoversUnder σ I a v) (part : h.takesPart t.root = true)
    (first : E.rootVer t.root = some old) (last : I.rootVer t.root = some now)
    (typed : E.tyOf old = some ty) (finish : contentValue (evalAll σ v I) now = some y)
    (projection : E.projectionOf t.root = t.projection)
    (parents : ∀ q, LandsFrom t.projection base parent p q →
      (y.at? q).bind Owned.tag? = some 0 ∧ (x.at? q).bind Owned.tag? = some 0)
    {r : String} {ls : List HeaderLoc} {l : HeaderLoc} {target : RefTarget} {z : Option Owned}
    (describes : h.describesInput I = true) (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls)
    (hv : I.rootVer r = some ver) (root : t.root = l.root) (single : l.numbered = false) (empty : l.suffix = [])
    (proj : target.projection = t.projection) (ordinary : target.entriesLength = false)
    (apart : ApartIn parent)
    (value : ∀ o, contentValue (evalAll σ v E) old = some o →
      z = some (headerOverlay σ t.projection.isSome o x ty (h.placesOf t.root)))
    (keys : Prelude.KeySet) (selectors : List Place) :
    ∀ e ∈ heldPlaces (.range p.keyedBase (keys.keys.map p.entry) selectors),
      target.placed σ l base parent (some ty) z (some el) e = true := by
  obtain ⟨o, start, named⟩ := n.backedge laws wf wi formed kept next cover part first last typed
    finish projection parents
  exact named.placed laws wi describes hr hl hv root single empty proj ordinary
    apart (.inl (value o start)) keys selectors

end Kernel.StateProof.SavedInput
