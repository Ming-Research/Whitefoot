module

public import Whitefoot.DescribeProof.HeldReferences.Alive

/-!
# Paths that survive a call

Retain the places with unchanged tags strictly above them. To rule
out a new typed place below a word, follow the new path just until
it enters the word. This works even for a slot step that crosses
several physical path components at once.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof ReferencesSelect

variable {σ : StateSetting} {s t : Store} {A : Place → σ.Ty → Prop}

def TagsAbove (s t : Store) (x : Place) : Prop :=
  ∀ d : Place, d.covers x = true → d ≠ x → tagAt t d = tagAt s d

def UnchangedAbove (s t : Store) (A : Place → σ.Ty → Prop) (x : Place) (ty : σ.Ty) : Prop :=
  A x ty ∧ TagsAbove s t x

theorem TagsAbove.upper {x y : Place} (same : TagsAbove s t x) (over : y.covers x = true) :
    TagsAbove s t y := by
  intro d above ne
  exact same d (covers_through above over) fun eq => ne (covers_antisymm above (eq.symm ▸ over))

theorem aligned_return (al : Aligned σ s A) : Aligned σ t (UnchangedAbove s t A) :=
  aligned_tags (aligned_sub al (fun _ _ h => h.1)) fun _ _ h => h.2

theorem reached_prefix {x : Place} (same : TagsAbove s t x)
    {tags : Path → Option Nat} {tu ty : σ.Ty} {q : Path} (way : TypeLeads σ tags tu q ty)
    (u : Place) (eq : tags = tagsAt t u) (above : x.covers (u.below q) = true) :
    ∃ z tz, LedFrom σ s u tu z tz ∧ x.covers z = true := by
  induction way generalizing u with
  | nil =>
    exact ⟨u, _, ledFrom_self s u _, by simpa [Place.below] using above⟩
  | @cons tags tu p q mid el step rest ih =>
    by_cases over : x.covers u = true
    · exact ⟨u, tu, ledFrom_self s u tu, over⟩
    have under : u.covers (u.below (p ++ q)) = true :=
      covers_iff.2 ⟨rfl, List.prefix_append u.path _⟩
    have strict : u ≠ x := fun e => over (by rw [e]; exact covers_self _)
    have tag := same u ((covers_comparable under above).resolve_right over) strict
    have first : LedFrom σ s u tu (u.below p) mid := by
      refine ⟨p, rfl, ?_⟩
      have start : TypeStep σ (tagsAt s u []) tu p mid := by
        have nil : u.below [] = u := by simp [Place.below]
        rw [eq] at step
        simpa only [tagsAt, nil, tag] using step
      simpa using (TypeLeads.cons (tags := tagsAt s u) p [] mid mid start (.nil _ _))
    obtain ⟨z, tz, tail, hz⟩ := ih (u.below p) (by rw [eq, tagsAt_below])
      (by simpa [Place.below, List.append_assoc] using above)
    exact ⟨z, tz, ledFrom_trans first tail, hz⟩

theorem placed_return {x : Place × σ.Ty} (same : TagsAbove s t x.1) (was : Placed σ s A x) :
    Placed σ t (UnchangedAbove s t A) x ∧
      (Wordlike σ t (UnchangedAbove s t A) x.1 → Wordlike σ s A x.1) := by
  rcases was with one | word
  · refine ⟨.inl ⟨one, same⟩, fun w => ?_⟩
    have off := w x.1 x.2 ⟨_, _, ⟨one, same⟩, ledFrom_self t _ _⟩
    rw [covers_self] at off
    cases off
  refine ⟨.inr (word.map fun x up one => ?_), fun _ => word.beside⟩
  rintro y ty ⟨u, tu, hu, q, rfl, way⟩
  refine Bool.eq_false_iff.2 fun over => ?_
  obtain ⟨z, tz, path, hz⟩ := reached_prefix (same.upper up) way u rfl over
  exact absurd hz (by rw [one z tz ⟨u, tu, hu.1, path⟩]; decide)

theorem settled_return {S : State σ} {v : SValuation} {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (was : Settled σ S v s A tg h ty) (now : targetAt σ S v t tg h ty = true)
    (held : ∀ x ∈ heldPlaces h, TagsAbove s t x)
    (anchor : ∀ x ∈ anchors h, TagsAbove s t x) :
    Settled σ S v t (UnchangedAbove s t A) tg h ty := by
  have keep := fun (x : Place × σ.Ty) (hx : x ∈ h.typedPlaces ty) => placed_return (held _ (places_held hx)) (was.places x hx)
  refine ⟨now, fun x hx => (keep x hx).1, fun x hx w => was.word x hx ((keep x hx).2 w), ?_, ?_, was.fixed⟩
  · rintro p ver baseTy parent hp hr ht hb y hy ⟨x, mem, over⟩
    exact (placed_return ((mem.elim (anchor x) (held x)).upper over)
      (was.base p ver baseTy parent hp hr ht hb y hy ⟨x, mem, over⟩)).1
  · rintro par way sourceTy g hc ht hg y hy ⟨x, mem, over⟩
    exact (placed_return ((anchor x mem).upper over)
      (was.source par way sourceTy g hc ht hg y hy ⟨x, mem, over⟩)).1

end Kernel.DescribeProof.HeldReferences
