module

public import Whitefoot.StateProof.Header.Names

/-! # An overlay changes only named parts [STATE-5]

The induction for written versions uses this direction independently
of the proof that every named part was taken from the other content.
-/

@[expose] public section

namespace Kernel.StateProof.HeaderPlaces

variable {σ : StateSetting}

theorem room_differs {N R : PlaceSet} (closed : ∀ r s, N r → N (r ++ s)) {h o w : Owned} {q : Path}
    (d : DiffersAt N R o w) (named : N (tagsTo (some o) q) ∨ R (tagsTo (some o) q)) :
    DiffersAt N R o (roomFrom h w q) := by
  unfold roomFrom
  split
  · next hp t ps hp' t' qs hw hh =>
    split
    · next hc =>
      cases hs : w.setAt q (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) with
      | none => exact d
      | some z => exact d.grow closed named hw hs hc.2.2
    · exact d
  · exact d

/-- A path of one content that a list names is named by its tags in another
that differs only at what the list names. -/
theorem named_back {N R M : PlaceSet} (closed : ∀ r s, N r → N (r ++ s)) {o w : Owned} (d : DiffersAt N R o w) {p : Path}
    (h : M (tagsTo (some w) p)) : N (tagsTo (some o) p) ∨ M (tagsTo (some o) p) :=
  (d.tags closed p).imp id fun e => by rw [e]; exact h

theorem place_differs {cs : List ChangedPlace} {c : ChangedPlace} (hc : c ∈ cs) {projected : Bool} {ty : σ.Ty}
    {h o w : Owned} (d : DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o w) :
    DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (overlayPlace σ projected w h ty c) := by
  have closed := named_closed cs projected ty
  have rooms : ∀ (l : List Path) (x : Owned),
      (∀ q ∈ l, namedAt σ cs projected ty (tagsTo (some o) q) ∨ roomsAt σ cs projected ty (tagsTo (some o) q)) →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o x →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (l.foldl (roomFrom h) x) := by
    intro l
    induction l with
    | nil => exact fun _ _ d => d
    | cons q l ih =>
      exact fun x all d => ih _ (fun q hq => all q (List.mem_cons_of_mem _ hq))
        (room_differs closed d (all q List.mem_cons_self))
  have takes : ∀ (l : List Path) (x : Owned), (∀ q ∈ l, namedAt σ cs projected ty (tagsTo (some o) q)) →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o x →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (l.foldl (takeFrom h) x) := by
    intro l
    induction l with
    | nil => exact fun _ _ d => d
    | cons q l ih =>
      exact fun x all d => ih _ (fun q hq => all q (List.mem_cons_of_mem _ hq)) (take_differs d (all q List.mem_cons_self))
  refine takes _ _ (fun q hq => ?_) (rooms _ _ (fun q hq => ?_) d)
  · exact (named_back closed d (partsIn_named hc hq)).elim id id
  · exact named_back closed d (roomsIn_named hc hq)

/-- An overlay differs from the content it is laid over only at what the
places name, with room where a measure is one. -/
theorem overlay_differs (projected : Bool) (o h : Owned) (ty : σ.Ty) (cs : List ChangedPlace) :
    DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (headerOverlay σ projected o h ty cs) := by
  have all : ∀ (l : List ChangedPlace) (w : Owned), (∀ c ∈ l, c ∈ cs) →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o w →
      DiffersAt (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (headerOverlay σ projected w h ty l) := by
    intro l
    induction l with
    | nil => exact fun _ _ d => d
    | cons c l ih =>
      exact fun w sub d => ih _ (fun c hc => sub c (List.mem_cons_of_mem _ hc))
        (place_differs (sub c List.mem_cons_self) d)
  exact all cs o (fun _ hc => hc) (.same o)

end Kernel.StateProof.HeaderPlaces
