module

public import Whitefoot.RowProgress

/-! # Replay uses the supplied values even at a member call -/

@[expose] public section


namespace Kernel.RowProgress
namespace Replay

inductive Like : Held → Held → Prop where
  | owned {v} : Like (.owned v) (.owned v)
  | ref {p q a b} : Like (.ref p a) (.ref q b)
  | range {a b ps qs c d} : ps.length = qs.length → Like (.range a ps c) (.range b qs d)

theorem same (v : Held) : Like v v := by
  cases v <;> first | exact .owned | exact .ref | exact .range rfl

inductive Pair : Row Held → Row Held → Prop where
  | read {p q k l} : (∀ v, Pair (k v) (l v)) → Pair (.read p k) (.read q l)
  | consume {p q k l} : (∀ v, Pair (k v) (l v)) → Pair (.consume p k) (.consume q l)
  | stop {a b} : Pair (.outside a) (.outside b)
  | back {v w} : Like v w → Pair (Operand.back v) (Operand.back w)

theorem Pair.replay {r q} (h : Pair r q) {xs v} (ok : KeySite.replay r xs = some v) :
    ∃ w, KeySite.replay q xs = some w ∧ Like v w := by
  induction h generalizing xs with
  | read _ ih | consume _ ih =>
    cases xs with
    | nil => cases ok
    | cons a xs => exact ih a ok
  | stop => cases xs <;> cases ok
  | back h =>
    cases xs <;> cases ok
    exact ⟨_,rfl,h⟩

abbrev Both (k l : Held → Row Held) := ∀ v w, Like v w → Pair (k v) (l w)
abbrev Places (k l : KeyedPlace → Row Held) := ∀ p q, Pair (k p) (l q)

theorem key {ps qs : List Place} {k l : Prelude.MapKey → Row Held}
    (len : ps.length = qs.length) (next : ∀ bs, Pair (k bs) (l bs)) :
    Pair (Row.readKeyBytes ps k) (Row.readKeyBytes qs l) := by
  induction ps generalizing qs k l with
  | nil => cases qs <;> first | exact next [] | cases len
  | cons p ps ih =>
    cases qs with
    | nil => cases len
    | cons q qs =>
      simp only [Row.readKeyBytes]
      apply Pair.read
      intro v
      split
      · split
        · exact ih (Nat.succ.inj len) (fun bs => next _)
        · exact .stop
      · exact .stop

theorem run {a b v w i j} {sub} {k l : Held → Row Held}
    (base : Like a b) (lo : Like v w) (hi : Like i j) (next : Both k l) :
    Pair (withRun sub a v i k) (withRun sub b w j l) := by
  cases lo <;> cases hi <;> simp only [withRun] <;> try exact Pair.stop
  split
  · split
    · exact .stop
    cases base with
    | owned => exact .stop
    | range len =>
      simp only [len]
      split
      · exact .stop
      · exact next _ _ (.range (by simp [len]))
    | ref =>
      simp only
      repeat' first
        | exact .stop
        | exact next _ _ (.range (by simp [slotPlaces]))
        | (apply Pair.read; intro)
        | split
  · exact .stop

theorem element {a b v w} {k l : KeyedPlace → Row Held}
    (base : Like a b) (idx : Like v w) (next : Places k l) :
    Pair (match (generalizing := false) v with
      | .owned (.int 64 false n) =>
        match derefStep a (.index n.toNat) with
        | some (.inl q) => k {place := q,keys := a.selectors}
        | _ => .outside "a subscript past the elements of a range reference"
      | _ => .outside "a subscript offset that is no u64")
    (match (generalizing := false) w with
      | .owned (.int 64 false n) =>
        match derefStep b (.index n.toNat) with
        | some (.inl q) => l {place := q,keys := b.selectors}
        | _ => .outside "a subscript past the elements of a range reference"
      | _ => .outside "a subscript offset that is no u64") := by
  cases idx <;> try exact Pair.stop
  split
  · rename_i n _
    cases base <;> try exact Pair.stop
    rename_i ps qs _ _ len
    by_cases lt : n.toNat < ps.length
    · simp only [derefStep,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (show n.toNat < qs.length by omega),
        Option.map_some]
      exact next _ _
    · simp only [derefStep,List.getElem?_eq_none (show ps.length ≤ n.toNat by omega),
        List.getElem?_eq_none (show qs.length ≤ n.toNat by omega),Option.map_none]
      exact .stop
  · exact .stop


theorem count {k l} (h : Both k l) : Both (withCount k) (withCount l) := by
  intro v w f
  cases f with
  | range e => simp only [withCount,derefStep,e]; exact h _ _ .owned
  | _ => exact .stop

theorem pages (size : Nat) {k l} (h : Both k l) : Both (withPageCount size k) (withPageCount size l) := by
  intro v w f
  cases f with
  | owned =>
    simp only [withPageCount]
    split
    · exact h _ _ .owned
    · exact .stop
  | _ => exact .stop

theorem descriptor (d : DescriptorBorrow) (p q : KeyedPlace) {k l} (h : Both k l) :
    Both (fun v => withDescriptor d p v k) (fun w => withDescriptor d q w l) := by
  intro v w like
  cases like <;> try exact Pair.stop
  simp only [withDescriptor]
  split
  · exact .stop
  apply Pair.read
  intro value
  split
  · exact .stop
  · exact run .ref .owned .owned h

set_option maxHeartbeats 800000 in
theorem pair (prm : RowParams) (src : Source) (a b : ActId) (sc : List (String × String)) (fuel : Nat) :
    (∀ n k l, Both k l → Pair (withAtom prm src a sc fuel n k) (withAtom prm src b sc fuel n l)) ∧
    (∀ n k l, Places k l → Pair (withPlace prm src a sc fuel n k) (withPlace prm src b sc fuel n l)) ∧
    (∀ ss p q k l, Places k l → Pair (withSteps prm src a sc fuel p ss k) (withSteps prm src b sc fuel q ss l)) ∧
    (∀ n k l, Both k l → Pair (withRunOf prm src a sc fuel n k) (withRunOf prm src b sc fuel n l)) ∧
    (∀ v w, Like v w → ∀ s ss k l, Places k l →
      Pair (withRangeStep prm src a sc fuel v s ss k) (withRangeStep prm src b sc fuel w s ss l)) ∧
    (∀ v w, Like v w → ∀ ss k l, Places k l →
      Pair (withElement prm src a sc fuel v ss k) (withElement prm src b sc fuel w ss l)) := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intros <;>
      simp only [withAtom,withPlace,withSteps,withRunOf,withRangeStep,withElement] <;> exact Pair.stop
  | succ fuel ih =>
    obtain ⟨atom,place,steps,runOf,range,elem⟩ := ih
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro n k l h
      simp only [withAtom,Row.mapEntries,Row.readKeySet,KeyedPlace.borrowed]
      repeat' first
        | exact Pair.stop
        | exact runOf _ _ _ h
        | exact atom _ _ _ (descriptor _ _ _ h)
        | exact descriptor _ _ _ h _ _ Like.owned
        | exact runOf _ _ _ (count h)
        | exact atom _ _ _ (count h)
        | exact h _ _ Like.owned
        | exact h _ _ Like.ref
        | exact h _ _ (Like.range (by simp))
        | exact h _ _ (same _)
        | exact count h _ _ (same _)
        | exact pages _ h _ _ (same _)
        | (apply place; intro p q)
        | (apply Pair.read; intro; try unfold withEntriesLength)
        | (apply Pair.consume; intro)
        | dsimp only
        | split
    · intro n k l h
      simp only [withPlace]
      repeat' first | exact Pair.stop | exact steps _ _ _ _ _ h | split
    · intro ss p q k l h
      cases ss with
      | nil => simp only [withSteps]; exact h _ _
      | cons s ss =>
        simp only [withSteps]
        split
        · split <;> first | exact steps _ _ _ _ _ h | exact Pair.stop
        · split <;> first | exact steps _ _ _ _ _ h | exact Pair.stop
        · apply Pair.read
          intro v
          repeat' first
            | exact Pair.stop
            | exact steps _ _ _ _ _ h
            | exact range _ _ (same _) _ _ _ _ h
            | exact elem _ _ (same _) _ _ _ h
            | split
        · split
          · exact range _ _ .ref _ _ _ _ h
          split
          · apply atom
            intro v w hv
            cases hv <;> try exact Pair.stop
            unfold withSlot
            repeat' first
              | exact Pair.stop
              | exact steps _ _ _ _ _ h
              | dsimp only
              | (apply Pair.read; intro)
              | split
          · apply atom
            intro v w hv
            cases hv <;> try exact Pair.stop
            exact key (by assumption) (fun _ => steps _ _ _ _ _ h)
          · exact Pair.stop
        · exact Pair.stop
    · intro n k l h
      simp only [withRunOf,withRunBase]
      apply place
      intro p q
      split
      · apply Pair.read
        intro v
        apply atom
        intro _ _ lo
        apply atom
        intro _ _ hi
        exact run (same _) lo hi h
      · apply atom
        intro _ _ lo
        apply atom
        intro _ _ hi
        exact run .ref lo hi h
    · intro v w base s ss k l h
      simp only [withRangeStep]
      split
      · apply atom
        intro _ _ lo
        apply atom
        intro _ _ hi
        exact run base lo hi fun _ _ good => elem _ _ good _ _ _ h
      · exact Pair.stop
    · intro v w base ss k l h
      cases ss with
      | nil => simp only [withElement]; exact Pair.stop
      | cons s ss =>
        simp only [withElement]
        split
        · split
          · exact Pair.stop
          split
          · exact Pair.stop
          apply atom
          intro x y good
          exact element (k := fun p => withSteps prm src a sc fuel p ss k) (l := fun p => withSteps prm src b sc fuel p ss l) base good (fun p q => steps ss p q k l h)
        · exact Pair.stop

theorem width {prm : RowParams} {src : Source} {a : ActId} {sc fuel n xs base ps ds}
    (found : KeySite.replay (withAtom prm src a sc fuel n Operand.back) xs = some (.range base ps ds))
    (b : ActId) :
    ∃ q qs via, KeySite.replay (withAtom prm src b sc fuel n Operand.back) xs = some (.range q qs via) ∧
      ps.length = qs.length := by
  obtain ⟨v,e,h⟩ := ((pair prm src a b sc fuel).1 n _ _ (fun _ _ f => Pair.back f)).replay found
  cases h
  exact ⟨_,_,_,e,by assumption⟩
end Replay

end Kernel.RowProgress
