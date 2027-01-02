module

public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# The walks that give an evaluation's acts at more fuel (#2031)

The acts of an atom, a place and its steps come from walks over their trees
with fuel. A walk that ends gives the same acts with more fuel
(`walks_more`), so what a `match` reads of its scrutinee's place is what the
scrutinee's evaluation read (`scrutinee_acts`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

variable {σ : StateSetting}

/-- An option that has a value has the same one here. -/
def Same {α : Type} (o o' : Option α) : Prop := ∀ r, o = some r → o' = some r

theorem same_none {α : Type} {o : Option α} : Same none o := fun _ h => by cases h

theorem same_refl {α : Type} (o : Option α) : Same o o := fun _ h => h

theorem same_bind {α β : Type} {o o' : Option α} {f f' : α → Option β} (h : Same o o') (rest : ∀ x, Same (f x) (f' x)) :
    Same (o.bind f) (o'.bind f') := fun r e => by
  obtain ⟨x, hx, e⟩ := Option.bind_eq_some_iff.1 e
  rw [h x hx]
  exact rest x r e

theorem same_map {α β : Type} {o o' : Option α} {f : α → β} (h : Same o o') : Same (o.map f) (o'.map f) := fun r e => by
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  rw [h x hx, ← e] <;> rfl

/-- The walks give at one more fuel what they give at this. -/
structure WalksMore (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Same (atomActs rd name fuel a) (atomActs rd name (fuel + 1) a)
  run : ∀ name run e, Same (runActs rd name fuel run e) (runActs rd name (fuel + 1) run e)
  measure : ∀ name p b how, Same (measureActs rd name fuel p b how) (measureActs rd name (fuel + 1) p b how)
  place : ∀ name p, Same (placeActs rd name fuel p) (placeActs rd name (fuel + 1) p)
  steps : ∀ name j ss, Same (stepsActs rd name fuel j ss) (stepsActs rd name (fuel + 1) j ss)

theorem walks_more (rd : ActReads σ) : ∀ fuel, WalksMore rd fuel
  | 0 => by
    refine ⟨fun _ _ r h => ?_, fun _ _ _ r h => ?_, fun _ _ _ _ r h => ?_, fun _ _ r h => ?_, fun _ _ _ r h => ?_⟩
    · unfold atomActs at h; cases h
    · unfold runActs at h; cases h
    · unfold measureActs at h; cases h
    · unfold placeActs at h; cases h
    · unfold stepsActs at h; cases h
  | fuel + 1 => by
    have ih := walks_more rd fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · exact same_refl _
      · split
        · exact same_map (ih.run _ _ _)
        · split
          · exact same_bind (ih.place _ _) fun _ => same_bind (ih.place _ _) fun _ => same_refl _
          · exact same_bind (ih.place _ _) fun _ => same_refl _
      · exact same_none
      · split
        · exact same_refl _
        · exact same_bind (ih.place _ _) fun _ => same_refl _
      · split
        · exact same_map (ih.measure _ _ _ _)
        · exact same_bind (ih.place _ _) fun _ => same_refl _
      · exact same_none
    · unfold runActs
      exact same_bind (ih.place _ _) fun _ => same_bind (ih.atom _ _) fun _ => same_bind (ih.atom _ _) fun _ =>
        same_refl _
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · exact same_map (ih.run _ _ _)
        · exact same_bind (ih.place _ _) fun _ => same_refl _
      | _ =>
        unfold measureActs
        exact same_bind (same_refl _) fun _ => same_bind (ih.place _ _) fun _ => same_refl _
    · unfold placeActs
      split
      · refine same_bind (same_refl _) fun _ => ?_
        dsimp only
        split
        · refine same_bind (same_refl _) fun _ => same_bind (ih.run _ _ _) fun _ => ?_
          exact same_bind (ih.steps _ _ _) fun _ => same_refl _
        · split
          · split
            · exact same_map (ih.steps _ _ _)
            · exact same_map (ih.steps _ _ _)
          · exact same_refl _
      · exact same_none
    · cases ss with
      | nil =>
        unfold stepsActs
        exact same_refl _
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · exact same_none
            intro r h
            split at h
            · next one two =>
              rw [ih.atom _ _ _ one, ih.steps _ _ _ _ two]
              exact h
            · cases h
          · split
            · exact same_none
            · exact same_none
            · exact same_map (ih.steps _ _ _)
        · exact same_none

/-- The scrutinee's acts are those of its place, then the read that names its
value, and, where it moves the place, the place's consumption. -/
theorem scrutinee_acts {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {name v : String} {e p : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd σ.truth fuel name e = some (acts, v))
    (is : (∃ w, savedOffset? w p = none ∧ e.kids = [.node "atom" [.leaf w, p]]) ∨ e.kids = [.node "atom" [p]] ∧ p.prod = "place") :
    v = name ∧ ((∃ as q read, placeActs rd name fuel p = some (as, q) ∧ q.reading name = some read ∧
      (e.kids = [.node "atom" [p]] ∧ acts = as ++ [read] ∨ ∃ root, q = { q with root := some root, through := none } ∧
        acts = as ++ [read, .write root [] .consumed (name ++ " consumed")])) ∨
      e.kids = [.node "atom" [p]] ∧ (rd.measure p).isSome = true) := by
  have atom : ∃ ak, e.kids = [.node "atom" ak] ∧ ((∃ w, savedOffset? w p = none ∧ ak = [.leaf w, p]) ∨ ak = [p] ∧ p.prod = "place") := by
    rcases is with ⟨w, moves, hk⟩ | ⟨hk, place⟩
    · exact ⟨_, hk, .inl ⟨w, moves, rfl⟩⟩
    · exact ⟨_, hk, .inr ⟨rfl, place⟩⟩
  obtain ⟨ak, hk, shape⟩ := atom
  have h : atomActs rd name fuel (.node "atom" ak) = some (acts, v) := by
    have one : exprActs prm sp src rd σ.truth fuel name e = atomActs rd name fuel (.node "atom" ak) := by
      unfold exprActs
      rw [hk] <;> rfl
    rw [← one]
    exact h
  cases fuel with
  | zero =>
    unfold atomActs at h
    cases h
  | succ fuel =>
    rcases shape with ⟨w, moves, rfl⟩ | ⟨rfl, place⟩
    · have h : ((placeActs rd name fuel p).bind fun (as, q) =>
          match q.root, q.through with
          | some root, none =>
            if q.path.isEmpty then
              some (as ++ [Act.read name root [], .write root [] .consumed (name ++ " consumed")], name)
            else none
          | _, _ => none) = some (acts, v) := by
        unfold atomActs at h
        simp only [Tree.kids, moves] at h
        exact h
      obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next root hr ht =>
        split at h
        · next whole =>
          cases h
          refine ⟨rfl, .inl ⟨as, q, .read name root [], (walks_more rd fuel).place _ _ _ hp, ?_, .inr ⟨root, ?_, rfl⟩⟩⟩
          · unfold PlaceAt.reading
            rw [ht, hr, List.isEmpty_iff.1 whole] <;> rfl
          · rw [← hr, ← ht]
        · cases h
      · cases h
    · obtain ⟨pk, rfl⟩ : ∃ pk, p = .node "place" pk := by
        cases p with
        | leaf _ => exact absurd (show "" = "place" from place) (by decide)
        | node q l =>
          have place : q = "place" := place
          rw [place]
          exact ⟨l, rfl⟩
      cases measured : rd.measure (.node "place" pk) with
      | some how =>
        have name' : v = name := by
          have h : (match rd.measure (.node "place" pk) with
              | some (b, how) => (measureActs rd name fuel (.node "place" pk) b how).map fun as => (as, name)
              | none => (placeActs rd name fuel (.node "place" pk)).bind fun (as, q) =>
                  (q.reading name).bind fun act => some (as ++ [act], name)) = some (acts, v) := by
            unfold atomActs at h
            exact h
          rw [measured] at h
          obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          rfl
        exact ⟨name', .inr ⟨hk, rfl⟩⟩
      | none =>
        have h : (match rd.measure (.node "place" pk) with
            | some (b, how) => (measureActs rd name fuel (.node "place" pk) b how).map fun as => (as, name)
            | none => (placeActs rd name fuel (.node "place" pk)).bind fun (as, q) =>
                (q.reading name).bind fun act => some (as ++ [act], name)) = some (acts, v) := by
          unfold atomActs at h
          exact h
        rw [measured] at h
        obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨read, hr, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact ⟨rfl, .inl ⟨as, q, read, (walks_more rd fuel).place _ _ _ hp, hr, .inl ⟨hk, rfl⟩⟩⟩

end Kernel.DescribeProof.RootTypes
