module

public import Whitefoot.OwnProofs.SlotOfFit

/-! # Fixed number tables inside typed values

A map's slots and its length table both use sparse storage. Only the
latter defaults to numbers. No other part of a fitted value can store
a sparse value with that default, even below another map's payload.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns.NumberTables

def Fixed (a : Owned) : Prop :=
  ∀ r m, a.at? r = some (.keyed m) → m.numbers = .map true → m = .nil (.map true)

def Children (ps : Parts) : Prop :=
  ∀ i a, ps.get? i = some (some a) → Fixed a

private theorem empty : Children .nil := by
  intro i a h
  cases h

private theorem full {v : Owned} {ps : Parts} (one : Fixed v) (rest : Children ps) :
    Children (.full v ps) := by
  rintro (_ | i) a h
  · cases h
    exact one
  · exact rest i a h

private theorem agg {hp : Bool} {tag : Nat} {ps : Parts} (parts : Children ps) :
    Fixed (.agg hp tag ps) := by
  rintro (_ | ⟨i,r⟩) m at_ numbers
  · cases at_
  · simp only [Owned.at?] at at_
    split at at_
    · next w hw => exact parts i w hw r m at_ numbers
    · contradiction

private theorem integer {b : Nat} {s : Bool} {z : Int} : Fixed (.int b s z) := by
  rintro (_ | ⟨_,_⟩) _ h <;> cases h

private theorem unit : Fixed .unit := by
  rintro (_ | ⟨_,_⟩) _ h <;> cases h

private theorem table : Fixed (.keyed (.nil (.map true))) := by
  rintro (_ | ⟨i,r⟩) m h
  · cases h
    exact fun _ => rfl
  · exact integer (b := 64) (s := false) (z := i) r m h

private theorem words : ∀ ps : Parts, ps.wordsOnly = true → Children ps
  | .nil, _ => empty
  | .vacant _, h => by cases h
  | .full v ps, h => by
    cases v <;> try contradiction
    exact full integer (words ps h)

variable {Ty : Type} {tc : TypeCells Ty} {n : Nat} {t : Ty}

private theorem fields (ih : ∀ u w, fitsF tc n u w [] = true → Fixed w) :
    ∀ k ts ps, partsFitF (fitsF tc n) [] k ts ps = true → Children ps
  | _, [], .nil, _ => empty
  | k, t :: ts, .full w ps, h => by
    simp only [partsFitF, pathsUnder, List.filterMap_nil, List.contains_nil, Bool.false_or,
      Bool.and_eq_true] at h
    exact full (ih t w h.1) (fields ih (k + 1) ts ps h.2)
  | _, _ :: _, .vacant _, h => by cases h
  | _, [], .full _ _, h => by cases h
  | _, [], .vacant _, h => by cases h
  | _, _ :: _, .nil, h => by cases h

private theorem slots (ih : ∀ u w, fitsF tc n u w [] = true → Fixed w) (e : Ty) :
    ∀ k ps, slotsFitF (fitsF tc n e) [] k ps = true → Children ps
  | _, .nil, _ => empty
  | k, .full w ps, h => by
    have split : fitsF tc n e w [] = true ∧ slotsFitF (fitsF tc n e) [] (k+1) ps = true :=
      Bool.and_eq_true_iff.mp h
    exact full (ih e w split.1) (slots ih e (k+1) ps split.2)
  | k, .vacant ps, h => by
    rintro (_ | i) a read
    · cases read
    · exact slots ih e (k+1) ps h i a read

private theorem tail {l c : Int} {ps : Parts} (h : afterSlots tc t l c ps = true) : Children ps := by
  unfold afterSlots at h
  split at h
  · exact empty
  · exact full (agg (words _ (Bool.and_eq_true_iff.mp h).2)) empty
  · contradiction

private theorem entries (ih : ∀ u w, fitsF tc n u w [] = true → Fixed w) {e : Ty} {s : Sparse}
    (absent : fitsF tc n e (.agg false 0 .nil) [] = true)
    (fit : s.fits (fitsF tc n e) [] 0 = true) : Fixed (.keyed s) := by
  rintro (_ | ⟨i,r⟩) m at_ numbers
  · cases at_
    rw [Sparse.fits_numbers _ _ fit] at numbers
    contradiction
  · simp only [Owned.at?] at at_
    split at at_
    · next w hw => exact ih e w (entry_fit_except absent fit hw rfl) r m at_ numbers
    · contradiction

theorem of_fit : ∀ n t v, fitsF tc n t v [] = true → Fixed v := by
  intro fuel
  induction fuel with
  | zero => intro t v h; cases h
  | succ n ih =>
    intro t v fit
    cases v with
    | agg hp tag ps =>
      cases el : tc.elem t with
      | some e =>
        by_cases keyed : tc.keyed t = true
        · obtain ⟨_, _, rfl, absent, cells⟩ := keyed_fit_except fit rfl el keyed
          exact agg (full unit (full integer (full unit (full (entries ih absent cells) (full table empty)))))
        · have shape := (storage_fit_except fit rfl el).1.resolve_left keyed
          generalize hv : Owned.agg hp tag ps = a at shape fit ⊢
          unfold windowShapedExcept at shape
          split at shape
          · have bounds := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp shape).1).2
            simp only [fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte, el, keyed,
              Bool.and_eq_true] at fit
            apply agg
            exact full integer (full integer (full integer
              (full (agg (slots ih e 0 _ fit.2.2.1)) (tail bounds))))
          · contradiction
      | none =>
        apply agg
        simp only [fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte, el, Bool.and_eq_true] at fit
        have body := fit.2
        split at body
        · split at body
          · exact words _ (Bool.and_eq_true_iff.mp body).1
          · exact fields ih _ _ _ body
        · have chosen := (Bool.and_eq_true_iff.mp body).2
          split at chosen
          · exact fields ih _ _ _ chosen
          · contradiction
    | keyed => cases fit
    | _ => rintro (_ | ⟨_,_⟩) _ h <;> cases h

end Kernel.DescribeProof.Returns.NumberTables
