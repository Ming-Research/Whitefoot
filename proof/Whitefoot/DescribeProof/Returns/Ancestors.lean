module

public import Whitefoot.DescribeProof.Returns.Taken
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Follows
public import Whitefoot.StateProof.Selections

/-!
# Physical parents of the places resolved at a call

A version starts at a captured value or projects a run. Above that
value a physical path may pass through a map. Within the version the
row checks the shape of every parent even when the final slot is empty.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

variable {s : Store} {p : Place}

theorem above_present {a : Owned} (here : ownedAt s p = some a)
    (i : Nat) (lt : i < p.path.length) : ParentAt s ⟨p.root, p.path.take i⟩ := by
  let z : Place := ⟨p.root, p.path.take i⟩
  have atPart := ownedAt_suffix s z (p.path.drop i)
  simp only [z, List.take_append_drop, here] at atPart
  obtain ⟨b, hb, part⟩ := Option.bind_eq_some_iff.mp atPart.symm
  rw [List.drop_eq_getElem_cons lt] at part
  cases b with
  | agg => exact Or.inl ⟨_, _, _, ownedAt_get hb⟩
  | keyed => exact Or.inr ⟨_, ownedAt_get hb⟩
  | _ => cases part

private theorem above_path {r : Path}
    (whole : r = [] → (ownedAt s p).isSome = true)
    (below : ∀ j < r.length, ((ownedAt s ⟨p.root, p.path ++ r.take j⟩).map Owned.writeShape).join.isSome = true)
    (i : Nat) (lt : i < (p.path ++ r).length) :
    ParentAt s ⟨p.root, (p.path ++ r).take i⟩ := by
  rw [List.length_append] at lt
  by_cases h : i < p.path.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt h)]
    have present : (ownedAt s p).isSome = true := by
      by_cases nil : r = []
      · exact whole nil
      have first := below 0 (List.length_pos_iff.mpr nil)
      simp only [List.take_zero, List.append_nil] at first
      cases he : ownedAt s p with
      | none => rw [he] at first; cases first
      | some => rfl
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp present
    exact above_present ha i h
  · let j := i - p.path.length
    have shape := below j (by unfold j; omega)
    rw [show i = p.path.length + j by unfold j; omega, List.take_add, List.take_left, List.drop_left]
    cases he : ownedAt s ⟨p.root, p.path ++ r.take j⟩ with
    | none => rw [he] at shape; cases shape
    | some a =>
      rw [he] at shape
      cases a with
      | agg => exact Or.inl ⟨_, _, _, ownedAt_get he⟩
      | keyed => exact Or.inr ⟨_, ownedAt_get he⟩
      | _ => cases shape

private theorem stored_shape {w a : Owned} {q : Path} (alike : writesAlike w a q = true)
    (i : Nat) (lt : i < q.length) : ((a.at? (q.take i)).map Owned.writeShape).join.isSome = true := by
  have above := (takes_of_alike alike).above (q.take i) (List.take_prefix i q) fun eq => by
    have len := congrArg List.length eq
    rw [List.length_take] at len
    omega
  rw [← writeShapeAt_some, ← above.1]
  exact above.2

/-- Only a write of an entire projected element needs separate evidence
of its presence. Every other write has a stored base or a checked parent. -/
theorem row_parents {src : RangeSource} {base : Option Place} {parent : Option Held}
    {w a : Owned} {q : Path} (stored : src.stored base parent s = some a)
    (path : src.versionPath base parent p = some q) (alike : writesAlike w a q = true)
    (element : ∀ x b es ks (i : Nat), src.projection = some x → parent = some (.range b es ks) →
      es[i]? = some p → q = [i] → (ownedAt s p).isSome = true) :
    ∀ i < p.path.length, ParentAt s ⟨p.root, p.path.take i⟩ := by
  have land := versionPath_lands path
  unfold RangeSource.stored at stored
  cases pr : src.projection with
  | none =>
    rw [pr] at land stored
    obtain ⟨b, rfl, rfl⟩ := land
    change ownedAt s b = some a at stored
    apply above_path (p := b) (r := q)
    · intro _
      rw [stored]
      rfl
    · intro j hj
      rw [ownedAt_suffix, stored]
      exact stored_shape alike j hj
  | some x =>
    rw [pr] at land stored
    obtain ⟨b, es, ks, i, e, r, rfl, he, rfl, rfl⟩ := land
    change some (projectRange s es) = some a at stored
    cases stored
    apply above_path (p := e) (r := r)
    · rintro rfl
      simp only [List.append_nil] at element
      exact element x b es ks i pr rfl he rfl
    · intro j hj
      have shape := stored_shape alike (j + 1) (by simp only [List.length_cons]; omega)
      rw [List.take_succ_cons, projectRange_at, he] at shape
      exact shape

private theorem selected_path {src : RangeSource} {base : Option Place} {parent : Option Held}
    {w a : Owned} {c : Held} (sel : src.selected base parent c w = some a)
    (mem : p ∈ heldPlaces c) : ∃ q, src.versionPath base parent p = some q := by
  cases c with
  | owned => cases mem
  | ref b ks =>
    have same := List.mem_singleton.mp (show p ∈ [b] from mem)
    subst b
    obtain ⟨q, hq, _⟩ := Option.bind_eq_some_iff.mp
      (show (src.versionPath base parent p).bind w.at? = some a from sel)
    exact ⟨q, hq⟩
  | range b es ks =>
    change src.contents base parent (some (.range b es ks)) (some w) = some a at sel
    unfold RangeSource.contents at sel
    have hlen : derefStep (.range b es ks) .len = some (.inr es.length) := rfl
    simp only [Option.bind_eq_bind, Option.bind_some, hlen] at sel
    obtain ⟨_, paths, _⟩ := Option.bind_eq_some_iff.mp sel
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (show p ∈ es from mem)
    obtain ⟨q, found⟩ := some_of_mapM _ paths i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    exact ⟨q, by simpa only [derefStep, hi, Option.map_some] using found⟩

/-- If the version path is just the number of a projected element, a
reference through which it is written must name that element itself.
No nonempty proper prefix of that path can denote a physical place. -/
private theorem projected_here {src : RangeSource} {base : Option Place}
    {b : RunBase} {es ks : List Place} {i : Nat} {x : String} {z : Place} {q : Path}
    (pr : src.projection = some x) (apart : placesApart es = true)
    (path : src.versionPath base (some (.range b es ks)) p = some [i])
    (start : src.versionPath base (some (.range b es ks)) z = some q)
    (covers : z.covers p = true) : z = p := by
  have sep : StateProof.CallWrites.Apart (.range b es ks) := by
    intro b' es' ks' eq
    cases eq
    exact apart
  have hp := path_range pr path
  have hz := path_range pr start
  obtain ⟨tail, eq⟩ := placeOf_order sep hz hp covers
  cases q with
  | nil => cases hz
  | cons j r =>
    have len := congrArg List.length eq
    simp only [List.length_cons, List.length_nil, List.length_append] at len
    have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
    rw [nil, List.append_nil] at eq
    rw [eq] at hz
    exact Option.some.inj (hz.symm.trans hp)

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {info : CallInfo σ}

private theorem projection_apart (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    {r ver x : String} {b : RunBase} {es ks : List Place} (root : st.rootVer r = some ver)
    (pr : st.projectionOf r = some x)
    (parent : (st.projectionOf r).bind (contentIn (evalAll σ v st)) = some (.range b es ks)) :
    placesApart es = true := by
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) (mem_of_lookup _ root)
  have proj := pr
  unfold State.projectionOf at pr
  cases hf : st.formal? r with
  | none => rw [hf] at pr; cases pr
  | some d =>
    have hx : d.capture = x := by
      rw [hf] at pr
      cases hm : d.mode with
      | none => simp [hm, guard, option_failure] at pr
      | some _ => simpa [hm, guard] using pr
    unfold RootAgreement at agree
    rw [hf] at agree
    dsimp only at agree
    obtain ⟨c, _, F⟩ := Iterations.formalParts_of laws agree
    have cap := F.capture
    rw [hx] at cap
    rw [proj, Option.bind_some, cap] at parent
    cases parent
    have typed := F.held
    simp only [captureTyped, Bool.and_eq_true] at typed
    exact typed.1.1.2

/-- The argument supplies the initial contents of the places it holds.
The row itself supplies the rest of the path, including empty slots. -/
theorem call_parents {Z : Root → Prop} {vacant : List Place} (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (present : ∀ e ∈ callWrites σ info st.canon, ∀ c,
      contentIn (evalAll σ v st) (st.canon e.1) = some c →
      ∀ z ∈ heldPlaces c, Z z.root ∧ (∀ d ∈ vacant, d.overlaps z = false) ∧
        (ownedAt a.store z).isSome = true) :
    ∀ w ∈ callPlaces σ st info v a.store, Z w.2.root ∧ (∀ d ∈ vacant, d.overlaps w.2 = false) ∧
      ∀ i < w.2.path.length,
      ParentAt a.store ⟨w.2.root, w.2.path.take i⟩ := by
  rintro ⟨r, z⟩ hz
  obtain ⟨e, he, t, _, rfl, among⟩ := mem_callPlaces.mp hz
  cases hp : rowPlaces σ st v a.store e.1 t e.2 with
  | none => rw [hp] at among; cases among
  | some ps =>
    rw [hp] at among
    obtain ⟨c, ty, w, stored, target, hc, _, hw, hs, sel, places, each⟩ := rowPlaces_spec hp
    obtain ⟨q, path, alike⟩ := each z among
    unfold RowRegion.places at places
    dsimp only at places
    obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp places
    obtain ⟨part, _, physical⟩ := Extend.mapM_mem _ mapped z among
    obtain ⟨u, hu, over⟩ := FollowsProof.physical_held physical
    obtain ⟨rooted, clear, here⟩ := present e he c hc u hu
    refine ⟨(ov_covers_iff.mp over).1.symm ▸ rooted,
      fun d hd => ov_apart_of_covers (clear d hd) (ov_covers_refl d) over, ?_⟩
    refine row_parents hs path alike ?_
    intro x b es ks i pr parent _ index
    obtain ⟨ver, root, _⟩ := Option.bind_eq_some_iff.mp hw
    have apart := projection_apart laws cover root pr parent
    obtain ⟨l, start⟩ := selected_path sel hu
    unfold pathOf at path
    rw [parent, index] at path
    rw [parent] at start
    have eq := projected_here pr apart path start over
    exact eq ▸ here

end Kernel.DescribeProof.Returns
