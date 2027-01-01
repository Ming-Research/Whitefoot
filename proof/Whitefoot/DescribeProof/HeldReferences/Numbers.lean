module

public import Whitefoot.DescribeProof.HeldReferences.Settle
public import Whitefoot.DescribeProof.WaysKept.SelectedLength
public import Whitefoot.DescribeProof.Expressions.PlaceIs
public import Whitefoot.DescribeProof.ClauseReads.Selected

/-! # A reference to the number of selected entries

The scalar is in a fixed table, outside the version paths of a projected
range. Its physical check suffices for typing even at an empty selection.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof Kernel.WaysKept

variable {σ : StateSetting} {s t : Store} {w : EntriesWord} {h : Held}

theorem saved_bound {base : Option Place} {parent : Option Held} {ty : Option σ.Ty}
    (saved : EntriesWord.saved σ base parent ty h = some w) : w.count < 2 ^ 64 := by
  unfold EntriesWord.saved at saved
  obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
  obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
  cases h with
  | owned _ | range _ _ _ => cases saved
  | ref q ks =>
    cases parent with
    | some cap =>
      obtain ⟨_, view, saved⟩ := Option.bind_eq_some_iff.mp saved
      obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
      cases Option.some.inj saved
      unfold EntriesWord.ofView at view
      obtain ⟨_, _, view⟩ := Option.bind_eq_some_iff.mp view
      split at view
      · obtain ⟨_, lt, view⟩ := Option.bind_eq_some_iff.mp view
        cases Option.some.inj view
        exact of_guard_some lt
      · cases view
    | none =>
      obtain ⟨_, _, saved⟩ := Option.bind_eq_some_iff.mp saved
      try dsimp only at saved
      split at saved
      · obtain ⟨_, test, saved⟩ := Option.bind_eq_some_iff.mp saved
        cases Option.some.inj saved
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp (of_guard_some test)).1
      · cases saved

/-- The address and selectors determine the word, even when the known
path stops at a common prefix of several maps. -/
theorem number_word {projected empty : Bool} {parent : Held} {ty : Option σ.Ty} {q m : Place}
    (found : numberAt σ s projected empty parent ty h q m = true) :
    ∃ u : EntriesWord, u.held = h ∧ u.count < 2 ^ 64 ∧ (ownedAt s u.map).any u.inMap = true := by
  unfold numberAt at found
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp found).2 with own | there
  · obtain ⟨u, saved, ok⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp own).2
    exact ⟨u, eq_of_beq (Bool.and_eq_true_iff.mp ok).1, saved_bound saved, (Bool.and_eq_true_iff.mp ok).2⟩
  · obtain ⟨u, named, ok⟩ := (Option.any_eq_true _ _).mp there
    obtain ⟨same, bound⟩ := MapPaths.ofHeld_at named
    exact ⟨u, same, bound,
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2⟩

theorem word_typed (laws : StateLaws σ) (bound : w.count < 2 ^ 64)
    (table : (ownedAt s w.map).any w.inMap = true) :
    ReferentThere σ s (σ.int 64 false) w.held := by
  have fits : inRange 64 false w.count = true := by
    simp only [inRange, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _, by omega⟩
  have typed := laws.count_words.whole _ fits
  exact ⟨w.value, FormsProof.number_stored table, Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed laws typed, typed⟩⟩

variable {st : State σ} {v : SValuation} {tg : RefTarget} {ty : σ.Ty} {q : Place} {ks : List Place}

/-- The explicit length branch is for a saved or element capture.
The plain branch of targetAt ignores the flag. -/
theorem length_word (laws : StateLaws σ) (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (at_ : targetAt σ st v s tg (.ref q ks) ty = true) :
    ty = σ.int 64 false ∧ ∃ u : EntriesWord, u.held = .ref q ks ∧ u.count < 2 ^ 64 ∧
      (ownedAt s u.map).any u.inMap = true := by
  obtain ⟨_, _, _, _, _, _, _, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll σ v st) (tyOf := st.tyOf) at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rcases source with ⟨plain, _⟩ | ⟨_, _, no, _⟩ | ⟨_, _, _, same, _, _, check⟩ | ⟨_, _, _, _, _, no, _⟩
  · exact absurd plain other
  · cases length.symm.trans no
  · obtain ⟨_, _, hit⟩ := (Option.any_eq_true _ _).mp check
    exact ⟨laws.same_ty _ _ same, number_word hit⟩
  · cases length.symm.trans no

theorem length_typed (laws : StateLaws σ) (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (at_ : targetAt σ st v s tg (.ref q ks) ty = true) :
    ReferentThere σ s ty (.ref q ks) := by
  obtain ⟨rfl, u, same, bound, table⟩ := length_word laws length other at_
  rw [← same]
  exact word_typed laws bound table

/-- The scalar case of a uniquely selected reference. A cover that may
also describe ordinary places does not certify a scalar on its own. -/
def SelectsLength (st : State σ) (v : SValuation) (s : Store) (x : String)
    (q : Place) (ks : List Place) (ty : σ.Ty) : Prop :=
  ∃ tg, (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧
    tg.entriesLength = true ∧ tg.capture ≠ .plain ∧ targetAt σ st v s tg (.ref q ks) ty = true

theorem SelectsLength.facts {x : String} (sel : SelectsLength st v s x q ks ty) (laws : StateLaws σ) :
    SelectedSource σ st v s x (.ref q ks) ty ∧ ty = σ.int 64 false ∧ ReferentThere σ s ty (.ref q ks) := by
  obtain ⟨tg, one, length, other, hit⟩ := sel
  exact ⟨⟨tg, one, hit⟩, (length_word laws length other hit).1, length_typed laws length other hit⟩

/-- Between two stores, the number check recovers the type as well as
the target. No premise about an element being occupied is needed. -/
theorem length_kept (laws : StateLaws σ) (tables : TablesKept s t (.ref q ks))
    (walk : ∀ p ver baseTy parent, v.place tg.root = some p → st.rootVer tg.root = some ver →
      st.isVer ver = true → st.tyOf ver = some baseTy →
      parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent → ∀ m : Place,
      selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path = some m → m.covers q = true →
      selectedPlace σ t (contentIndex (evalAll σ v st)) baseTy parent tg.path = some m)
    (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (at_ : targetAt σ st v s tg (.ref q ks) ty = true) :
    targetAt σ st v t tg (.ref q ks) ty = true ∧ ReferentThere σ t ty (.ref q ks) := by
  have now := length_target_moves tables walk length at_
  exact ⟨now, length_typed laws length other now⟩

/-- What the number of a map's selected entries needs of a change of the store besides
the covered places: where the map lies outside each element a range formal captured,
its table stays. Only the length of the formal's own selection lies there. -/
def OwnTables (st : State σ) (v : SValuation) (s t : Store) (tg : RefTarget) (h : Held) : Prop :=
  ∀ c g, st.projectionOf tg.root = some c → contentIn (evalAll σ v st) c = some g → tg.path = [] →
    (∀ u : EntriesWord, u.held = h → ∀ y ∈ heldPlaces g, y.covers u.map = false) → TablesKept s t h

private theorem shared_number {parent : Held} {tp : Option σ.Ty} {m : Place} {proj empty : Bool}
    (shares : ∀ y ∈ heldPlaces parent, ∀ x : Place, y.covers x = true → ownedAt t x = ownedAt s x)
    (tables : (proj && empty) = true →
      (∀ u : EntriesWord, u.held = h → ∀ y ∈ heldPlaces parent, y.covers u.map = false) → TablesKept s t h)
    (base : (proj && empty) = false → ownedAt t m = ownedAt s m)
    (ok : numberAt σ s proj empty parent tp h q m = true) :
    numberAt σ t proj empty parent tp h q m = true := by
  have keep : (proj && empty) = true → ∀ u : EntriesWord, MapPaths.holds s h u = true → MapPaths.holds t h u = true := by
    intro branch u valid
    obtain ⟨same, table⟩ := Bool.and_eq_true_iff.mp valid
    by_cases over : ∃ y ∈ heldPlaces parent, y.covers u.map = true
    · obtain ⟨y, hy, over⟩ := over
      exact Bool.and_eq_true_iff.mpr ⟨same, by rw [shares y hy _ over]; exact table⟩
    obtain ⟨x, here, good⟩ := (Option.any_eq_true _ _).mp table
    have fixed := tables branch (fun z eq y hy => by
      rw [MapPaths.held_inj (eq.trans (eq_of_beq same).symm)]
      exact Bool.eq_false_iff.mpr fun yes => over ⟨y, hy, yes⟩) u (eq_of_beq same) x here good
    unfold Place.below at fixed
    rw [ownedAt_suffix] at fixed
    obtain ⟨y, there, next⟩ := Option.bind_eq_some_iff.mp fixed
    exact Bool.and_eq_true_iff.mpr ⟨same,
      (Option.any_eq_true _ _).mpr ⟨y, there, MapPaths.inMap_iff.mpr next⟩⟩
  unfold numberAt at ok ⊢
  obtain ⟨over, hit⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨over, Bool.or_eq_true_iff.mpr ?_⟩
  rcases Bool.or_eq_true_iff.mp hit with own | there
  · obtain ⟨branch, own⟩ := Bool.and_eq_true_iff.mp own
    obtain ⟨u, at_, valid⟩ := (Option.any_eq_true _ _).mp own
    exact .inl (Bool.and_eq_true_iff.mpr
      ⟨branch, (Option.any_eq_true _ _).mpr ⟨u, at_, keep branch u valid⟩⟩)
  obtain ⟨u, named, ok⟩ := (Option.any_eq_true _ _).mp there
  obtain ⟨ok, part⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨valid, upper⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨same, table⟩ := Bool.and_eq_true_iff.mp valid
  have eq : ownedAt t u.map = ownedAt s u.map := by
    cases proj with
    | true =>
      obtain ⟨_, es, _, rfl, covered⟩ := Held.holds_range (q := u.map) part
      obtain ⟨y, hy, over⟩ := List.any_eq_true.mp covered
      exact shares y hy _ over
    | false =>
      obtain ⟨r, parts⟩ := covers_split upper
      rw [parts, ownedAt_suffix, ownedAt_suffix, base rfl]
  exact .inr ((Option.any_eq_true _ _).mpr ⟨u, named, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨same, by rw [eq]; exact table⟩, upper⟩, part⟩⟩)

/-- During a wait, agreement at the covered places gives the root walk and
all the projected slots. Only the length of a projected root's own selection needs
separate evidence about its fixed table. -/
theorem length_shared_root (laws : StateLaws σ) {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) (same : ∀ y ∈ coverPlaces σ st v a, y.root = q.root → ∀ x : Place, y.covers x = true → ownedAt t x = ownedAt s x)
    (tables : OwnTables st v s t tg (.ref q ks))
    (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (at_ : targetAt σ st v s tg (.ref q ks) ty = true) :
    targetAt σ st v t tg (.ref q ks) ty = true ∧ ReferentThere σ t ty (.ref q ks) := by
  suffices now : targetAt σ st v t tg (.ref q ks) ty = true from
    ⟨now, length_typed laws length other now⟩
  obtain ⟨p, k, b, hp, hr, hv, ht, source⟩ := sourceAt_of_targetAt (v' := v)
    (memo := evalAll σ v st) (tyOf := st.tyOf) at_ (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  rcases source with ⟨plain, _⟩ | ⟨_, _, no, _⟩ | ⟨_, _, _, _, parent, hb, hit⟩ | ⟨_, _, _, _, _, no, _⟩
  · exact absurd plain other
  · cases length.symm.trans no
  rotate_left
  · cases length.symm.trans no
  have inside := parent_inside cover hr hp hb
  have roots : ∀ y ∈ heldPlaces parent, y.root = q.root := by
    obtain ⟨p', _, place, _, under⟩ := target_root cover at_
    rw [cover.2.1] at hp
    obtain rfl := Option.some.inj (place.symm.trans hp)
    exact fun y hy => (parent_roots cover hr place hb y hy).trans (under q (.inl List.mem_cons_self)).symm
  have equal : ∀ y ∈ heldPlaces parent, ownedAt t y = ownedAt s y :=
    fun y hy => same y (inside y hy) (roots y hy) y (covers_self _)
  obtain ⟨m, named, check⟩ := (Option.any_eq_true _ _).mp hit
  have physical := shared_number (t := t) (fun y hy => same y (inside y hy) (roots y hy))
    (fun own separate => by
      obtain ⟨some_, nil⟩ := Bool.and_eq_true_iff.mp own
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp some_
      rw [hc] at hb
      exact tables c parent hc hb (List.isEmpty_iff.mp nil) separate) (by
    intro nonempty
    split at named
    · next empty =>
      cases Option.some.inj named
      have unproj : st.projectionOf tg.root = none := by
        cases e : st.projectionOf tg.root with
        | none => rfl
        | some c => simp [e, empty] at nonempty
      rw [unproj] at hb
      cases Option.some.inj hb
      exact equal _ List.mem_cons_self
    · obtain ⟨y, hy, over⟩ := source_covers named
      exact same _ (inside _ (places_held hy)) (roots _ (places_held hy)) _ over) check
  have found : (pathPlace σ st v t tg p b parent).any
      (numberAt σ t (st.projectionOf tg.root).isSome tg.path.isEmpty parent (pathTy σ b tg.path) (.ref q ks) q) = true := by
    unfold pathPlace
    rw [selected_shared equal]
    exact (Option.any_eq_true _ _).mpr ⟨m, named, physical⟩
  unfold pathPlace at found
  cases saved : tg.capture.isSaved with
  | true =>
    simp [targetAt, hp, hr, hv, ht, hb, other, saved, length] at at_ ⊢
    exact ⟨at_.1, by simpa using found⟩
  | false =>
    cases cap : tg.capture with
    | plain => exact absurd cap other
    | saved _ => rw [cap] at saved; cases saved
    | element par below =>
      cases ht' : (st.tyOf par).bind σ.referent with
      | none => simp [targetAt, hp, hr, hv, ht, hb, cap, ht', Capture.isSaved] at at_
      | some u =>
      cases hg : contentIn (evalAll σ v st) par with
      | none => simp [targetAt, hp, hr, hv, ht, hb, cap, ht', hg, Capture.isSaved] at at_
      | some g =>
        simp [targetAt, hp, hr, hv, ht, hb, cap, ht', hg, length, Capture.isSaved] at at_ ⊢
        exact ⟨at_.1, by simpa using found⟩
    | _ => simp [targetAt, hp, hr, hv, ht, hb, cap, Capture.isSaved] at at_

theorem length_shared (laws : StateLaws σ) {a : ArrivalAt σ}
    (cover : CoversUnder σ st a v) (same : Shared (coverPlaces σ st v a) s t)
    (tables : OwnTables st v s t tg (.ref q ks))
    (length : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (at_ : targetAt σ st v s tg (.ref q ks) ty = true) :
    targetAt σ st v t tg (.ref q ks) ty = true ∧ ReferentThere σ t ty (.ref q ks) := by
  exact length_shared_root laws cover (fun y hy _ => same y hy) tables length other at_

end Kernel.DescribeProof.HeldReferences
