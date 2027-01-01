module

public import Whitefoot.StateProof.Header.Names

/-! # An overlay changes only named parts [STATE-5]

The induction for written versions uses this direction independently
of the proof that every named part was taken from the other content.
-/

@[expose] public section

namespace Kernel.StateProof.HeaderPlaces

variable {σ : StateSetting}

/-- At a sparse slot the only nonempty aggregate is a Some payload. -/
theorem sparse_aggregate {s : Sparse} {i t : Nat} {hp : Bool} {ps : Parts}
    (read : s.get i = some (.agg hp t ps)) : hp = false ∧ (t = 1 ∨ ps = .nil) := by
  unfold Sparse.get at read
  cases cell : s.find? i with
  | none =>
    rw [cell] at read
    cases layout : s.numbers with
    | map b =>
      rw [layout] at read
      cases b <;> simp only [Sparse.unpack, Sparse.absent, Bool.false_eq_true, ↓reduceIte] at read
      · cases read
        exact ⟨rfl, .inr rfl⟩
      · cases read
    | filled w =>
      rw [layout] at read
      simp only [Sparse.unpack, Sparse.absent, Option.some.injEq, Owned.agg.injEq] at read
      obtain ⟨rfl, rfl, rfl⟩ := read
      exact ⟨rfl, .inl rfl⟩
  | some r =>
    rw [cell] at read
    by_cases empty : r = .nil
    · subst r
      cases read
    rw [Sparse.unpack_present empty] at read
    rcases Sparse.present_cases s.numbers r with e | ⟨e, _⟩ <;> rw [e] at read <;> cases read <;> simp

theorem sparse_unkeyed {s m : Sparse} {i : Nat} (read : s.get i = some (.keyed m)) : False := by
  unfold Sparse.get at read
  cases cell : s.find? i with
  | none =>
    rw [cell] at read
    cases layout : s.numbers with
    | map b =>
      rw [layout] at read
      cases b <;> simp [Sparse.unpack, Sparse.absent] at read
    | filled w =>
      rw [layout] at read
      simp [Sparse.unpack, Sparse.absent] at read
  | some r =>
    rw [cell] at read
    by_cases empty : r = .nil
    · subst r
      cases read
    rw [Sparse.unpack_present empty] at read
    rcases Sparse.present_cases s.numbers r with e | ⟨e, _⟩ <;> rw [e] at read <;> cases read

/-- Logical reach includes sparse keys regardless of their presence in the
finite encoding. -/
def HasStep (w : Owned) (q : Path) (i : Nat) : Prop :=
  (∃ hp t ps, w.at? q = some (.agg hp t ps) ∧ i < ps.length) ∨ ∃ s, w.at? q = some (.keyed s)

/-- A path that a content does not reach leaves it at some sequence. -/
theorem key_reaches_or {w : Owned} : ∀ p : Path, ReachesWithKeys w p ∨ ∃ q i, q ++ [i] <+: p ∧ ReachesWithKeys w q ∧
    ¬ HasStep w q i := by
  have ind : ∀ n (p : Path), p.length = n → ReachesWithKeys w p ∨ ∃ q i, q ++ [i] <+: p ∧ ReachesWithKeys w q ∧
      ¬ HasStep w q i := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [List.length_eq_zero_iff.1 hp]
      exact .inl (.nil w)
    | succ n ih =>
      intro p hp
      obtain ⟨q, i, rfl⟩ := snoc_of_ne (q := p) (fun h0 => by rw [h0] at hp; cases hp)
      rcases ih q (by simpa using hp) with h | ⟨q', j, pre, h⟩
      · by_cases e : HasStep w q i
        · refine .inl fun x j pre => ?_
          obtain ⟨r, hr⟩ := pre
          cases hr' : r with
          | nil =>
            rw [hr', List.append_nil] at hr
            obtain ⟨rfl, e'⟩ := List.append_inj' hr rfl
            cases e'
            exact e
          | cons k r' =>
            refine h x j ?_
            have := congrArg List.dropLast hr
            rw [List.dropLast_concat, List.dropLast_append_of_ne_nil (by rw [hr']; simp)] at this
            exact ⟨_, this⟩
        · exact .inr ⟨q, i, List.prefix_refl _, h, e⟩
      · exact .inr ⟨q', j, pre.trans (List.prefix_append _ _), h⟩
  exact fun p => ind _ p rfl

/-- The first missing step cannot be a key. Away from a replacement
it must cross the old end of a growing sequence. -/
theorem new_step {N R : PlaceSet} {w z : Owned} {q : Path} {i : Nat}
    (d : DiffersAt N R w z) (closed : ∀ r s, N r → N (r ++ s))
    (out : ¬ N (tagsTo (some w) q)) (old : ¬ HasStep w q i) (now : HasStep z q i) :
    R (tagsTo (some w) q) ∧ w.at? (q ++ [i]) = none := by
  have no : ¬ placesBelow N (tagsTo (some w) q) [] := by simpa [placesBelow] using out
  rcases d.at_ closed q with n | ⟨_, empty⟩ | ⟨u, v, hu, hv, diff⟩
  · exact absurd n no
  · rcases now with ⟨_, _, _, at_, _⟩ | ⟨_, at_⟩ <;> rw [empty] at at_ <;> cases at_
  rcases now with ⟨hp, t, ps', at_, below⟩ | ⟨s, at_⟩
  · obtain rfl := Option.some.inj (hv.symm.trans at_)
    rcases diff.to_agg with n | ⟨ps, rfl, len, _⟩
    · exact absurd n no
    have short : ps.length ≤ i := Nat.le_of_not_lt fun lt => old (.inl ⟨hp, t, ps, hu, lt⟩)
    rcases len with len | ⟨room, _⟩
    · omega
    refine ⟨by simpa [placesBelow] using room, ?_⟩
    rw [rel_at?_append, hu, Option.bind_some, at_part]
    exact past_end short
  · obtain rfl := Option.some.inj (hv.symm.trans at_)
    rcases diff.to_keyed with n | ⟨s', rfl, _⟩
    · exact absurd n no
    exact absurd (.inr ⟨s', hu⟩) old

theorem place_laid (h w : Owned) (projected : Bool) (ty : σ.Ty) (c : ChangedPlace) :
    Laid h w (overlayPlace σ projected w h ty c) (c.partsIn σ projected w ty (h.storedKeys (h.size + 1)))
      (c.roomsIn σ projected w ty (h.storedKeys (h.size + 1))) :=
  Laid.takes (c.partsIn σ projected w ty (h.storedKeys (h.size + 1))) [] _
    (Laid.rooms (c.roomsIn σ projected w ty (h.storedKeys (h.size + 1))) [] w (Laid.start h w))

/-- A listed path can traverse stored keys. Only the named prefix needs to
accept the replacement, even if the rest of the path changes shape. -/
theorem place_takes_listed (laws : StateLaws σ) {c : ChangedPlace} (hc : c.everyValue = false)
    {projected : Bool} {ty : σ.Ty} {h w : Owned} {p : Path}
    (named : namedAt σ [c] projected ty (tagsTo (some w) p))
    (above : HasAbove h p)
    (parts : ∀ q, q <+: p → FromEach σ (TagNames σ c) c projected ty (tagsTo (some w) q) →
      ListedIn (some w) q (h.storedKeys (h.size + 1)) ∧ (q = [] ∨ (w.setAt q (h.at? q)).isSome = true)) :
    (overlayPlace σ projected w h ty c).at? p = h.at? p := by
  obtain ⟨c', mem, s1, s2, e, n⟩ := named
  rw [List.mem_singleton.1 mem] at n
  obtain ⟨p1, p2, rfl, rfl, _⟩ := tags_split e
  have pre := List.prefix_append p1 p2
  obtain ⟨listed, put⟩ := parts p1 pre n
  refine at_below ((place_laid h w projected ty c).own p1 (named_partsIn laws hc n listed) ?_) pre
  exact put.imp_right fun set => ⟨set, above.above pre⟩

/-- A last step into a table can take even an implicit slot of another
table with the same representation. Earlier keys need only be reachable. -/
theorem replacement_fits {w h : Owned} {p : Path} (reach : ReachesWithKeys w p)
    (layout : ∀ q i, p = q ++ [i] → ∀ s, w.at? q = some (.keyed s) →
      ∃ t, h.at? q = some (.keyed t) ∧ s.numbers = t.numbers) :
    p = [] ∨ (w.setAt p (h.at? p)).isSome = true := by
  by_cases empty : p = []
  · exact .inl empty
  obtain ⟨q, i, rfl⟩ := snoc_of_ne empty
  refine .inr ((setAt_isSome q w i _).2 ?_)
  rcases reach q i (List.prefix_refl _) with ⟨hp, tag, ps, at_, lt⟩ | ⟨s, at_⟩
  · exact ⟨_, at_, setAt_lt lt _⟩
  obtain ⟨t, ht, same⟩ := layout q i rfl s at_
  refine ⟨_, at_, ?_⟩
  rw [rel_at?_append, ht, Option.bind_some, at_keyed]
  change (s.set? i (t.get i)).isSome = true
  have fits := congrArg Option.isSome (Sparse.set_get t i)
  simp only [Sparse.set?, Option.isSome_map, Option.isSome_some] at fits ⊢
  rw [same]
  exact fits

/-- For a listed walk only a named part ending at a key needs a compatible
table. In particular, a write below a payload ends at an aggregate. -/
theorem place_takes_compatible (laws : StateLaws σ) {c : ChangedPlace} (hc : c.everyValue = false)
    {projected : Bool} {ty : σ.Ty} {h w : Owned} {p : Path}
    (named : namedAt σ [c] projected ty (tagsTo (some w) p)) (above : HasAbove h p)
    (reach : ReachesWithKeys w p) (listed : ListedIn (some w) p (h.storedKeys (h.size + 1)))
    (layout : ∀ q i, q ++ [i] <+: p →
      FromEach σ (TagNames σ c) c projected ty (tagsTo (some w) (q ++ [i])) →
      ∀ s, w.at? q = some (.keyed s) → ∃ t, h.at? q = some (.keyed t) ∧ s.numbers = t.numbers) :
    (overlayPlace σ projected w h ty c).at? p = h.at? p := by
  refine place_takes_listed laws hc named above ?_
  intro r pre own
  refine ⟨listed.above pre, replacement_fits (fun q i sub => reach q i (sub.trans pre)) ?_⟩
  rintro q i rfl
  exact layout q i pre own

theorem room_differs {N R : PlaceSet} (closed : ∀ r s, N r → N (r ++ s)) {h o w : Owned} {q : Path}
    (d : DiffersAt N R o w) (named : N (tagsTo (some o) q) ∨ R (tagsTo (some o) q)) :
    DiffersAt N R o (roomFrom h w q) := by
  unfold roomFrom
  split
  · next hp t ps hp' t' qs hw hh =>
    split
    · cases hs : w.setAt q (some (.agg hp t (ps.withRoom (qs.length - ps.length)))) with
      | none => exact d
      | some z => exact d.grow closed named hw hs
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
