module

public import Whitefoot.StateProof.Header.KeptPlaces
public import Whitefoot.StateProof.CallWrites.Fold
public import Whitefoot.StateProof.CallWrites.Observed

/-!
# Places kept by the writes of a call [STATE-3, STATE-6]

Use the description of the complete row in `CallWrites.Became`. A path
under a written place has the shapes of the returned store all the way
from the root. Other paths have their old shapes. This includes overlapping
entries of the row, in either order. The windows a table row then gives are
followed in `WindowPlaces.lean`.
-/

@[expose] public section


namespace Kernel.StateProof

open NamedPlaces Kernel.StateProof.CallWrites

variable {σ : StateSetting} {o x y : Owned} {q : Path}

/-- The shape of every prefix, including whether the place itself
holds a value. The value may have changed. -/
def ShapesOn (o y : Owned) (q : Path) : Prop :=
  ∀ r : Path, r <+: q → shapeAt (some y) r = shapeAt (some o) r

/-- The shape of every proper prefix. What is at the place itself, and
whether there is anything, is not compared. -/
def ShapesAbove (o y : Owned) (q : Path) : Prop :=
  ∀ (r : Path) (i : Nat) (s : Path), q = r ++ i :: s → shapeAt (some y) r = shapeAt (some o) r

theorem ShapesOn.above (h : ShapesOn o y q) : ShapesAbove o y q :=
  fun r _ _ eq => h r ⟨_, eq.symm⟩

/-- An aggregate stays one of the same tag and size where the shape is the same. -/
theorem shape_agg {o y : Owned} {r : Path} {hp : Bool} {t : Nat} {ps : Parts} (old : o.at? r = some (.agg hp t ps))
    (same : shapeAt (some y) r = shapeAt (some o) r) :
    ∃ k xs, y.at? r = some (.agg k t xs) ∧ ps.length = xs.length := by
  rw [shapeAt_some, shapeAt_some, old] at same
  cases now : y.at? r with
  | none => rw [now] at same; cases same
  | some v =>
    rw [now] at same
    have shape : v.shape = (Owned.agg hp t ps).shape := Option.some.inj same
    obtain ⟨k, xs, rfl, len⟩ := header_agg
      (show SameHeader (.agg hp t ps) v from shape_parts shape.symm)
    exact ⟨k, xs, rfl, len⟩

theorem ShapesAbove.ancestor (h : ShapesAbove o y q) (st : Stands (some o) q)
    {r s : Path} {i : Nat} (eq : q = r ++ i :: s) :
    ∃ hp t ps, y.at? r = some (.agg hp t ps) ∧ i < ps.length ∧
      (y.at? r).bind Owned.tag? = (o.at? r).bind Owned.tag? := by
  obtain ⟨hp, t, ps, old, lt⟩ := st r i s eq
  change o.at? r = some (.agg hp t ps) at old
  obtain ⟨k, ys, now, len⟩ := shape_agg old (h r i s eq)
  exact ⟨k, t, ys, now, len ▸ lt, (congrArg (·.bind Owned.tag?) now).trans (congrArg (·.bind Owned.tag?) old).symm⟩

theorem ShapesAbove.tags (h : ShapesAbove o y q) (st : Stands (some o) q) : TagsKept (some o) (some y) q := by
  intro r i s eq
  obtain ⟨_, _, _, _, _, tag⟩ := h.ancestor st eq
  exact tag

/-- A location names the place still where the shapes above it are kept. -/
theorem NamedPlaces.Named.of_above {l : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T : SPath}
    (n : Named σ l projected o ty T el q) (h : ShapesAbove o y q) :
    Named σ l projected y ty T el q := by
  have st : Stands (some y) q := by
    intro r i s eq
    obtain ⟨hp, t, ps, found, lt, _⟩ := h.ancestor n.stands eq
    exact ⟨hp, t, ps, found, lt⟩
  exact ⟨wild_kept _ (h.tags n.stands) st n.along, st⟩

theorem NamedPlaces.Named.of_shapes {l : HeaderLoc} {projected : Bool} {ty el : σ.Ty} {T : SPath}
    (n : Named σ l projected o ty T el q) (h : ShapesOn o y q) :
    Named σ l projected y ty T el q :=
  n.of_above h.above

/-- Choose one comparison for a complete path. When a written prefix
exists, use the outermost such prefix to compare the parts below it. -/
theorem call_shapes {Q : Path → Prop} (mixed : Mixed Q o x y)
    (due : ∀ p, Q p → Due Q o x p) (q : Path) : ShapesOn o y q ∨ ShapesOn x y q := by
  by_cases changed : ∃ p, Q p ∧ p <+: q
  · obtain ⟨p, hp, pre⟩ := changed
    right
    intro r hr
    by_cases taken : ∃ d, Q d ∧ d <+: r
    · obtain ⟨d, hd, dr⟩ := taken
      obtain ⟨a, ha, ad, takes⟩ := taken_at due hd
      rw [shapeAt_some, shapeAt_some, mixed.under a r ha takes (ad.trans dr)]
    · have outside : ∀ d, Q d → ¬ d <+: r := fun d hd dr => taken ⟨d, hd, dr⟩
      have rp := (List.prefix_or_prefix_of_prefix hr pre).resolve_right (outside p hp)
      exact (mixed.above r outside).trans (shapeAt_of_parents (shape_over due hp rp outside).1)
  · exact .inl fun r hr => mixed.above r fun p hp pr => changed ⟨p, hp, pr.trans hr⟩

namespace SavedInput

variable {locs : List HeaderLoc} {root : String} {projection : Option String} {base : Option Place}
  {parent : Option Held} {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}

/-- The writes named by the row give one more content with the same
witness, even where they fill or empty a slot. -/
theorem NamesHeld.written {input old new : Option Held} {Q : Path → Prop}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs)
    (before : ownedOf old ∈ cs) (post : ownedOf input ∈ cs)
    (became : Became Q Q input new old) :
    NamesHeld σ locs root projection base parent ty refTy g (ownedOf new :: cs) := by
  intro p hp
  obtain ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, agree, all⟩ := n p hp
  have from_ : ∃ d ∈ cs, TagsKept d (ownedOf new) r := by
    rcases became with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨w, z, m, rfl, returned, rfl, mixed, due⟩
    · exact ⟨_, before, .refl _ _⟩
    · exact ⟨_, post, .refl _ _⟩
    · rcases call_shapes mixed due r with same | same
      · obtain ⟨_, eq, named⟩ := all _ before
        cases eq
        exact ⟨_, before, same.above.tags named.stands⟩
      · rw [returned] at post
        obtain ⟨_, eq, named⟩ := all _ post
        cases eq
        exact ⟨_, post, same.above.tags named.stands⟩
  obtain ⟨_, mem, tags⟩ := from_
  refine ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, agree.cons mem tags, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with rfl | h
  · rcases became with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨w, z, m, rfl, returned, rfl, mixed, due⟩
    · exact all _ before
    · exact all _ post
    · refine ⟨m, rfl, ?_⟩
      rcases call_shapes mixed due r with same | same
      · obtain ⟨_, eq, named⟩ := all _ before
        cases eq
        exact named.of_shapes same
      · rw [returned] at post
        obtain ⟨_, eq, named⟩ := all _ post
        cases eq
        exact named.of_shapes same
  · exact all c h

/-- Combine what a return keeps in storage with what the row changes
in the version. This only needs validity for the reference being kept.
The contents before the call are kept too, for the windows of a table row. -/
theorem NamesHeld.returned {s t : Store} {input old new : Option Held} {Q : Path → Prop}
    (n : NamesHeld σ locs root projection base parent ty refTy g
      [ownedOf old, storeView projection base parent s])
    {u : σ.Ty} (there : ReferentThere σ t u g) (same : ∀ p ∈ heldPlaces g, Above s t p)
    (post : ownedOf input = storeView projection base parent t) (became : Became Q Q input new old) :
    NamesHeld σ locs root projection base parent ty refTy g
      [ownedOf new, storeView projection base parent t, ownedOf old, storeView projection base parent s] := by
  have kept := n.kept (s := s) (List.mem_cons_of_mem _ List.mem_cons_self) (present_of_there there) same
  exact kept.written (input := input) (old := old) (List.mem_cons_of_mem _ List.mem_cons_self)
    (by rw [post]; exact List.mem_cons_self) became

end SavedInput
end Kernel.StateProof
