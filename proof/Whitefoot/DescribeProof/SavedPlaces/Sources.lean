module

public import Whitefoot.DescribeProof.SavedPlaces.Quiet

/-!
# The run a part was taken of [REF-1, STATE-3]

A part of a run keeps the run's name as its source, also after the binding of
the run was set to another run. Then no history says that the run's other
elements still have values. What keeps the part keeps the values above it, and
these are the values above the run (`SourceUnder`), so the run's locations name
its elements still.

Here is what forms a target with its source. `SourceNames` has what a write
keeps of them, and `Returns` what a call keeps.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.HeaderArrived StateProof.SavedInput HeldReferences

variable {σ : StateSetting} {S : State σ} {a : ArrivalAt σ} {v : SValuation}

/-- A write asks this of the reference it goes through (`throughPlace`). -/
theorem Sourced.heldWithin (laws : StateLaws σ) (wf : S.WellFormed = true) {t : RefTarget} {g : Held} {ref : String}
    (n : Sourced S v a t g) (has : S.has (S.canon ref) = true)
    (own : NamedReference S v a (S.canon ref) t.root g (S.locationsOf t (S.canon ref)))
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g) (ordinary : t.entriesLength = false) :
    Kernel.heldWithin σ S v t (t.capture.source (S.canon ref)) = true := by
  have direct : Kernel.heldWithin σ S v t (S.canon ref) = true := by
    have c := canon_of_has wf has
    exact NamedReference.heldWithin (a := a) laws (ref := S.canon ref) (by rw [c]; exact own) (by rw [c]; exact content) ordinary
  cases cap : t.capture with
  | element y below =>
    obtain ⟨h, hasY, value, _, _, names⟩ := n.2 y below cap
    have c := canon_of_has wf hasY
    exact NamedReference.heldWithin (a := a) laws (ref := y) (by rw [c]; exact names) (by rw [c]; exact value) ordinary
  | _ => exact direct

/-- More conditions on a path leave the locations of the other. -/
theorem locations_more (wf : S.WellFormed = true) {t t' : RefTarget} {y : String} (has : S.has y = true)
    (choice : t'.choice = t.choice) (cond : ∀ l ∈ t.cond, l ∈ t'.cond) :
    S.locationsOf t y ⊆ S.locationsOf t' y := by
  apply Locations.filtered_mono (f := State.onTargetPath t) (g := State.onTargetPath t') wf has
  intro u ok
  simp only [State.onTargetPath, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok ⊢
  exact ⟨ok.1.trans choice.symm, fun l h => cond l (ok.2 l h)⟩

/-- Another target of the same root and the same source: one below it, one a
join gives a further condition, or one with no source, as a header saves. -/
theorem Sourced.target (wf : S.WellFormed = true) {t t' : RefTarget} {g : Held} (n : Sourced S v a t g)
    (root : t'.root = t.root)
    (cap : ∀ y below, t'.capture = .element y below → (∃ way, t.capture = .element y way) ∧
      t'.choice = t.choice ∧ ∀ l ∈ t.cond, l ∈ t'.cond) : Sourced S v a t' g := by
  refine ⟨by rw [root]; exact n.1, fun y below eq => ?_⟩
  obtain ⟨⟨way, old⟩, choice, cond⟩ := cap y below eq
  obtain ⟨h, has, value, some_, under, ev, ver, names⟩ := n.2 y way old
  rw [root]
  exact ⟨h, has, value, some_, under, ev, ver, names.weaken (locations_more wf has choice cond) (fun _ h => h)⟩

/-- A reference to one place with no source. -/
theorem sourced_place {t : RefTarget} {p : Place} {ks : List Place}
    (cap : ∀ y below, t.capture ≠ .element y below) : Sourced S v a t (.ref p ks) :=
  ⟨under_ref p ks, fun y below eq => absurd eq (cap y below)⟩

/-- One of several places with no source, as a header or a parameter has it. -/
theorem sourced_level {t : RefTarget} {g : Held} (cap : ∀ y below, t.capture ≠ .element y below)
    (level : SourceUnder S v t.root g g) : Sourced S v a t g :=
  ⟨level, fun y below eq => absurd eq (cap y below)⟩

/-- A run is a part of the storage it was taken of, and no part of another reference. -/
theorem sourced_run {t : RefTarget} {g : Held} (run : t.capture.mode?.isSome = true)
    (level : SourceUnder S v t.root g g) : Sourced S v a t g :=
  sourced_level (fun y below eq => by rw [eq] at run; exact Bool.noConfusion (show false = true from run)) level

/-- The elements taken of one storage. -/
theorem under_run {projection : Option String} {base : Option Place} {parent : Option Held} {b : RunBase}
    {es ks : List Place} {ty : σ.Ty} (slots : ∀ e ∈ es, ∃ k, e = b.below (σ.toRelSetting.slotPath ty k)) :
    Under projection base parent (.range b es ks) (.range b es ks) :=
  under_slots (b := b.toPlace) (way := σ.slotsPath ty) slots

/-- Some of the elements of a run. -/
theorem run_part {b b' : RunBase} {es ks ks' : List Place} {l n : Nat} {c : Place}
    (mem : c ∈ heldPlaces (.range b ((es.drop l).take n) ks)) : c ∈ heldPlaces (.range b' es ks') :=
  List.mem_of_mem_drop (List.mem_of_mem_take (show c ∈ (es.drop l).take n from mem))

/-- A part of what `y` refers to. Its source is `y`, or the source of `y`. -/
theorem Sourced.part {y : String} {u t : RefTarget} {h : Held} {p : Place}
    {ks : List Place} {way : SPath} {old : State σ} (has : S.has y = true)
    (content : contentIn (evalAll σ v S) y = some h) (n : Sourced S v a u h)
    (named : NamedReference S v a y u.root h (S.locationsOf u y)) (part : old.partTarget y way u = some t)
    (below : ∃ e ∈ heldPlaces h, e.covers p = true) : Sourced S v a t (.ref p ks) := by
  have under : ∀ {k : Held}, SourceUnder S v u.root k h → SourceUnder S v u.root k (.ref p ks) := fun level =>
    Under.child level fun c hc => by
      obtain rfl := List.mem_singleton.1 (show c ∈ [p] from hc)
      exact below
  have some_ : ∃ c, c ∈ heldPlaces (.ref p ks) := ⟨p, List.mem_cons_self⟩
  unfold State.partTarget at part
  obtain ⟨ver, _, eq⟩ := Option.map_eq_some_iff.1 part
  cases cap : u.capture with
  | plain =>
    simp only [cap] at eq
    subst eq
    exact sourced_place fun _ _ no => by
      change Capture.plain = _ at no
      cases no
  | element y0 below0 =>
    simp only [cap] at eq
    subst eq
    refine ⟨under_ref p ks, fun y1 below1 same => ?_⟩
    obtain ⟨rfl, _⟩ := Capture.element.inj same
    obtain ⟨k, hasK, value, _, level, names⟩ := n.2 y0 below0 cap
    exact ⟨k, hasK, value, some_, under level, names⟩
  | _ =>
    simp only [cap] at eq
    subst eq
    refine ⟨under_ref p ks, fun y1 below1 same => ?_⟩
    obtain ⟨rfl, _⟩ := Capture.element.inj same
    exact ⟨h, has, content, some_, under n.1, named⟩

theorem NamedTarget.joined {t : RefTarget} (wf : S.WellFormed = true) {x y j : String} {g : Held}
    {ins : List String} {ty : σ.Ty} {i : Nat} (hx : S.has x = true) (type : S.tyOf y = S.tyOf x)
    (node : (⟨y, .ver (.joined j ins), ty⟩ : SNode σ) ∈ S.nodes) (input : ins[i]? = some x)
    (n : NamedTarget S v a x t g) : NamedTarget S v a y { t with cond := ⟨j, i⟩ :: t.cond } g :=
  ⟨n.1.joined wf hx type node input,
    n.2.target wf rfl fun _ below eq => ⟨⟨below, eq⟩, rfl, fun _ h => List.mem_cons_of_mem _ h⟩⟩

end Kernel.DescribeProof.SavedPlaces
