module

public import Whitefoot.ObligationProblem.Leaf
public import Whitefoot.StateProof.Writes.Observations

/-!
# How a write changes the integers of a value

`leaf_reach`: along a path that goes on below a part, a value holds what the
part does. `leaf_put`: a write of a value at a place gives, at and below the
place, the integers of the written value; `leaf_put_apart`: along a path
neither at or below the place nor above it, it keeps the old ones.
`walk_reach` ties the symbolic walk of a state's reads and writes
(`walkPath`) to these paths.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (PathVal isPrefix)
open StateProof

variable {σ : StateSetting} {L : Labels}

theorem labelAt_spec : ∀ {L : Labels} {l : Label} {n : Nat}, labelAt L l = some n → L[n]? = some l
  | [], _, _, h => nomatch h
  | x :: xs, l, n, h => by
    unfold labelAt at h
    split at h
    · next hx =>
      cases h
      rw [← hx]
      rfl
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      simpa using labelAt_spec hk

/-- Steps into parts that are one step are one path step, where no label is
listed twice. -/
theorem partStep_inj (hL : L.Nodup) {s t : PathVal} {o : ObservationStep} (hs : partStep L s = some o)
    (ht : partStep L t = some o) : s = t := by
  have look : ∀ {n m : Nat} {l : Label}, L[n]? = some l → L[m]? = some l → n = m := by
    intro n m l h1 h2
    obtain ⟨hn, e1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨hm, e2⟩ := List.getElem?_eq_some_iff.1 h2
    exact (List.Nodup.getElem_inj hL).1 (e1.trans e2.symm)
  cases s with
  | sub z =>
    cases t with
    | sub z' =>
      simp only [partStep, Option.some.injEq] at hs ht
      rw [← hs] at ht
      cases ht
      rfl
    | sel m =>
      simp only [partStep, Option.some.injEq] at hs
      subst hs
      simp only [partStep] at ht
      split at ht <;> simp at ht
  | sel n =>
    cases t with
    | sub z' =>
      simp only [partStep, Option.some.injEq] at ht
      subst ht
      simp only [partStep] at hs
      split at hs <;> simp at hs
    | sel m =>
      simp only [partStep] at hs ht
      split at hs
      · next f hf =>
        cases hs
        split at ht
        · next g hg =>
          cases ht
          rw [look hf hg]
        · cases ht
        · cases ht
      · next v f hf =>
        cases hs
        split at ht
        · cases ht
        · next u g hg =>
          cases ht
          rw [look hf hg]
        · cases ht
      · cases hs

/-- One more step of `leaf` into a part that holds a value. -/
theorem leaf_step {s : PathVal} {q : List PathVal} {w w' : Owned} {ty el : σ.Ty} {o : ObservationStep} {t : Path}
    (hs : partStep L s = some o) (hp : o.part σ w ty = some (t, el)) (ha : w.at? t = some w') :
    leaf σ L (s :: q) w ty = leaf σ L q w' el := by
  simp only [leaf, hs, hp, ha]

/-- Along a path that goes on below a part, a value holds what the part
does. -/
theorem leaf_reach : ∀ (p q : List PathVal) (w w' : Owned) (ty el : σ.Ty) (t : Path),
    reach σ L p w ty = some (t, el) → w.at? t = some w' → leaf σ L (p ++ q) w ty = leaf σ L q w' el
  | [], q, w, w', ty, el, t, h, ha => by
    simp only [reach, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Writes.at_nil] at ha
    cases ha
    rfl
  | s :: p, q, w, w', ty, el, t, h, ha => by
    unfold reach at h
    cases hs : partStep L s with
    | none => rw [hs] at h; cases h
    | some o =>
      rw [hs] at h
      dsimp only at h
      cases hp : o.part σ w ty with
      | none => rw [hp] at h; cases h
      | some e =>
        obtain ⟨t1, el1⟩ := e
        rw [hp] at h
        dsimp only at h
        split at h
        · next hq =>
          cases h
          cases p with
          | nil => exact leaf_step hs hp ha
          | cons _ _ => cases hq
        · cases hc : w.at? t1 with
          | none => rw [hc] at h; cases h
          | some c =>
            rw [hc] at h
            dsimp only at h
            obtain ⟨⟨r, el2⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
            cases he
            rw [rel_at?_append, hc, Option.bind_some] at ha
            rw [List.cons_append, leaf_step hs hp hc]
            exact leaf_reach p q c w' el1 _ r hr ha

/-- A step into a value finds the same part after a write below another
part, or below its own. -/
theorem part_kept (laws : StateLaws σ) {o o' : ObservationStep} {w w' : Owned} {ty el : σ.Ty} {t : Path}
    (hp : o.part σ w ty = some (t, el)) (hk : Writes.Keeps σ ty t w w') :
    o'.part σ w' ty = o'.part σ w ty := by
  have hlay := fun q => hk.layout q ((Writes.step_apart laws hp).2.1 q)
  cases o' with
  | field f => rfl
  | payload v f => simp only [ObservationStep.part, hk.tag]
  | index z =>
    have h1 : σ.slot ty w z = σ.slot ty w' z := (hlay (.slot z)).2
    simp only [ObservationStep.part, h1]
  | _ => rfl

/-- A write below a value keeps the variant it holds, so whether it lies in
its type's range. -/
theorem range_kept {w w' : Owned} {ty : σ.Ty} {i : Nat} {rest : Path} {y : Option Owned}
    (h : w.setAt (i :: rest) y = some w') : inTypeRange σ (.owned w') ty = inTypeRange σ (.owned w) ty := by
  rcases setAt_tag h with ⟨t, h1, h2⟩ | ⟨m, n, h1, h2⟩
  · cases w <;> simp only [Owned.tag?, reduceCtorEq, Option.some.injEq] at h1
    cases w' <;> simp only [Owned.tag?, reduceCtorEq, Option.some.injEq] at h2
    subst h1 h2
    unfold inTypeRange
    cases σ.range ty with
    | some p =>
      obtain ⟨lo, hi⟩ := p
      rfl
    | none =>
      cases σ.variants ty with
      | none => rfl
      | some vs => cases vs <;> rfl
  · subst h1 h2
    unfold inTypeRange
    cases σ.range ty with
    | some p =>
      obtain ⟨lo, hi⟩ := p
      rfl
    | none =>
      cases σ.variants ty with
      | none => rfl
      | some vs => cases vs <;> rfl

theorem endLeaf_kept (laws : StateLaws σ) {o : ObservationStep} {w w' : Owned} {ty el : σ.Ty} {t : Path}
    (hp : o.part σ w ty = some (t, el)) (hk : Writes.Keeps σ ty t w w') (hs : inTypeRange σ (.owned w') ty = inTypeRange σ (.owned w) ty)
    (hf : ∀ k, floatAt k w' = floatAt k w) (s : PathVal) : endLeaf σ L w' ty s = endLeaf σ L w ty s := by
  have hm : ∀ m, σ.measure ty m w' = σ.measure ty m w := fun m =>
    ((hk.layout (.measure m) ((Writes.step_apart laws hp).2.1 _)).2.2).symm
  cases s with
  | sub z => rfl
  | sel n =>
    simp only [endLeaf]
    split
    · rw [hm]
    · rw [hk.tag]
    · rw [hs]
    · rw [hf]
    · rw [hm]
    · rfl

/-- The part a place reaches and what a write there leaves: at the first
step, the part of the step with the write made below it. -/
theorem reach_cons {s : PathVal} {p : List PathVal} {w w' : Owned} {ty el : σ.Ty} {t : Path} {y : Option Owned}
    (h : reach σ L (s :: p) w ty = some (t, el)) (hw : w.setAt t y = some w') :
    ∃ o t1 el1 r, partStep L s = some o ∧ o.part σ w ty = some (t1, el1) ∧ t = t1 ++ r ∧
      ((p = [] ∧ r = [] ∧ el = el1 ∧ w'.at? t1 = y) ∨
        p ≠ [] ∧ ∃ c c', w.at? t1 = some c ∧ w'.at? t1 = some c' ∧ reach σ L p c el1 = some (r, el) ∧
          c.setAt r y = some c') := by
  unfold reach at h
  cases hs : partStep L s with
  | none => rw [hs] at h; cases h
  | some o =>
    rw [hs] at h
    dsimp only at h
    cases hp : o.part σ w ty with
    | none => rw [hp] at h; cases h
    | some e =>
      obtain ⟨t1, el1⟩ := e
      rw [hp] at h
      dsimp only at h
      have hne := Writes.part_ne_nil hp
      split at h
      · next hq =>
        cases h
        refine ⟨o, t, el, [], rfl, hp, (List.append_nil _).symm, Or.inl ⟨?_, rfl, rfl, ?_⟩⟩
        · cases p with
          | nil => rfl
          | cons _ _ => cases hq
        · obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
          exact (setAt_reads rest i w w' y hw).1
      · next hq =>
        cases hc : w.at? t1 with
        | none => rw [hc] at h; cases h
        | some c =>
          rw [hc] at h
          dsimp only at h
          obtain ⟨⟨r, el2⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
          cases he
          refine ⟨o, t1, el1, r, rfl, hp, rfl, Or.inr ⟨fun e => hq (by rw [e]; rfl), c, ?_⟩⟩
          have hrne : r ≠ [] := by
            cases p with
            | nil => exact absurd rfl hq
            | cons s' p' =>
              unfold reach at hr
              cases hs' : partStep L s' with
              | none => rw [hs'] at hr; cases hr
              | some o' =>
                rw [hs'] at hr
                dsimp only at hr
                cases hp' : o'.part σ c el1 with
                | none => rw [hp'] at hr; cases hr
                | some e' =>
                  obtain ⟨t2, el2⟩ := e'
                  rw [hp'] at hr
                  dsimp only at hr
                  have hne' := Writes.part_ne_nil hp'
                  split at hr
                  · cases hr
                    exact hne'
                  · cases hd : c.at? t2 with
                    | none => rw [hd] at hr; cases hr
                    | some d =>
                      rw [hd] at hr
                      dsimp only at hr
                      obtain ⟨x, _, hx⟩ := Option.map_eq_some_iff.1 hr
                      cases hx
                      intro hnil
                      exact hne' (List.append_eq_nil_iff.1 hnil).1
          rcases Writes.put_child hne hw with ⟨h1, _⟩ | ⟨a, b, h1, h2, _, h3⟩
          · exact absurd h1 hrne
          · rw [hc] at h1
            cases h1
            exact ⟨b, hc, h2, hr, h3⟩

/-- At and below the place written, a value holds what was written. -/
theorem leaf_put (laws : StateLaws σ) : ∀ (p q : List PathVal) (w w' y : Owned) (ty el : σ.Ty) (t : Path),
    p ≠ [] → reach σ L p w ty = some (t, el) → w.setAt t (some y) = some w' →
    leaf σ L (p ++ q) w' ty = leaf σ L q y el
  | [], _, _, _, _, _, _, _, h, _, _ => absurd rfl h
  | s :: p, q, w, w', y, ty, el, t, _, h, hw => by
    obtain ⟨o, t1, el1, r, hs, hp, rfl, hc⟩ := reach_cons h hw
    have hk := Writes.keeps_of_setAt laws ty (Writes.part_ne_nil hp) hw
    have hp' : o.part σ w' ty = some (t1, el1) := (part_kept laws hp hk).trans hp
    rw [List.cons_append]
    rcases hc with ⟨rfl, rfl, rfl, ha⟩ | ⟨hne, c, c', _, h2, h3, h4⟩
    · exact leaf_step hs hp' ha
    · rw [leaf_step hs hp' h2]
      exact leaf_put laws p q c c' y el1 el r hne h3 h4

/-- Along a path that starts with another step than the part written, a value
holds what it did. -/
theorem leaf_off (laws : StateLaws σ) (hL : L.Nodup) {s s' : PathVal} {q : List PathVal} {w w' : Owned}
    {y : Option Owned} {ty el1 : σ.Ty} {t1 r : Path} {o : ObservationStep} (hs : partStep L s = some o)
    (hp : o.part σ w ty = some (t1, el1)) (hw : w.setAt (t1 ++ r) y = some w') (he : s ≠ s') :
    leaf σ L (s' :: q) w' ty = leaf σ L (s' :: q) w ty := by
  have hk := Writes.keeps_of_setAt laws ty (Writes.part_ne_nil hp) hw
  have hsh : inTypeRange σ (.owned w') ty = inTypeRange σ (.owned w) ty := by
    obtain ⟨i, rest, hi⟩ := List.exists_cons_of_ne_nil (Writes.part_ne_nil hp)
    rw [hi] at hw
    exact range_kept hw
  simp only [leaf]
  cases ho : partStep L s' with
  | none =>
    dsimp only
    have hf : ∀ k, floatAt k w' = floatAt k w := by
      intro k
      obtain ⟨i, rest, hi⟩ := List.exists_cons_of_ne_nil (Writes.part_ne_nil hp)
      rw [hi] at hw
      rcases setAt_tag hw with ⟨_, ha, hb⟩ | ⟨_, _, rfl, rfl⟩
      · cases w <;> simp only [Owned.tag?, reduceCtorEq, Option.some.injEq] at ha
        cases w' <;> simp only [Owned.tag?, reduceCtorEq, Option.some.injEq] at hb
        rfl
      · rfl
    rw [endLeaf_kept laws hp hk hsh hf]
  | some o' =>
    dsimp only
    rw [part_kept laws hp hk]
    cases hp' : o'.part σ w ty with
    | none => rfl
    | some e =>
      obtain ⟨t2, el2⟩ := e
      dsimp only
      rcases (Writes.step_apart laws hp).1 o' t2 el2 hp' with ⟨rfl, _⟩ | hap
      · have hoo := laws.parts_distinct ty w o o' _ _ _ hp hp'
        subst hoo
        exact absurd (partStep_inj hL hs ho) he
      · rw [hk.other t2 hap]

/-- Along a path apart from the place written, a value holds what it did. -/
theorem leaf_put_apart (laws : StateLaws σ) (hL : L.Nodup) : ∀ (p q : List PathVal) (w w' : Owned)
    (y : Option Owned) (ty el : σ.Ty) (t : Path),
    reach σ L p w ty = some (t, el) → w.setAt t y = some w' → isPrefix p q = false → isPrefix q p = false →
    leaf σ L q w' ty = leaf σ L q w ty
  | [], _, _, _, _, _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, _, _, _, h => by cases h
  | s :: p, s' :: q, w, w', y, ty, el, t, h, hw, h1, h2 => by
    obtain ⟨o, t1, el1, r, hs, hp, rfl, hc⟩ := reach_cons h hw
    by_cases he : s = s'
    · subst he
      have h1' : isPrefix p q = false := by simpa [isPrefix] using h1
      have h2' : isPrefix q p = false := by simpa [isPrefix] using h2
      rcases hc with ⟨rfl, _⟩ | ⟨_, c, c', hc1, hc2, hc3, hc4⟩
      · cases h1'
      · have hk := Writes.keeps_of_setAt laws ty (Writes.part_ne_nil hp) hw
        rw [leaf_step hs ((part_kept laws hp hk).trans hp) hc2, leaf_step hs hp hc1]
        exact leaf_put_apart laws hL p q c c' y el1 el r hc3 hc4 h1' h2'
    · exact leaf_off laws hL hs hp hw he

/-- The walk of a symbolic path is the reach of the concrete one. -/
theorem walk_reach {idx : String → Option Int} {val : String → Int} (hidx : ∀ x z, idx x = some z → val x = z) :
    ∀ (path : SPath) (p : List PathVal) (w : Owned) (ty el : σ.Ty) (t : Path),
      concrete L val path = some p → walkPath σ idx w ty path = some (t, el) → reach σ L p w ty = some (t, el)
  | [], p, w, ty, el, t, hc, hw => by
    simp only [concrete, Option.some.injEq] at hc
    subst hc
    exact hw
  | s :: rest, p, w, ty, el, t, hc, hw => by
    -- one step into a part, whether or not the part holds a value
    have go : ∀ (pv : PathVal) (o : ObservationStep) (t1 : Path) (el1 : σ.Ty) (b : Bool) (q : List PathVal),
        partStep L pv = some o → o.part σ w ty = some (t1, el1) → concrete L val rest = some q →
        (match w.at? t1 with
          | some w' => (walkPath σ idx w' el1 rest).map fun (p, t) => (t1 ++ p, t)
          | none => if rest.isEmpty && b then some (t1, el1) else none) = some (t, el) →
        reach σ L (pv :: q) w ty = some (t, el) := by
      intro pv o t1 el1 b q h1 h2 h3 h4
      unfold reach
      simp only [h1, h2]
      cases hr : rest with
      | nil =>
        subst hr
        simp only [concrete, Option.some.injEq] at h3
        subst h3
        cases ha : w.at? t1 with
        | none =>
          rw [ha] at h4
          dsimp only at h4
          split at h4
          · simpa using h4
          · cases h4
        | some w' =>
          rw [ha] at h4
          simpa [walkPath] using h4
      | cons s' rest' =>
        have hq : q.isEmpty = false := by
          rw [hr] at h3
          cases s' <;> simp only [concrete] at h3
          · split at h3
            · cases h3
              rfl
            · cases h3
          · split at h3
            · cases h3
              rfl
            · cases h3
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h3
            rfl
        rw [hq]
        cases ha : w.at? t1 with
        | none =>
          rw [ha, hr] at h4
          cases h4
        | some w' =>
          rw [ha] at h4
          dsimp only at h4 ⊢
          obtain ⟨⟨r, el2⟩, hr1, hr2⟩ := Option.map_eq_some_iff.1 h4
          cases hr2
          rw [walk_reach hidx rest q w' el1 _ r h3 hr1]
          rfl
    cases s with
    | field f =>
      simp only [concrete, Label.ofStep, Option.bind_some] at hc
      cases hn : labelAt L (.field f) with
      | none => rw [hn] at hc; cases hc
      | some n =>
        cases hq : concrete L val rest with
        | none => rw [hn, hq] at hc; cases hc
        | some q =>
          rw [hn, hq] at hc
          cases hc
          simp only [walkPath] at hw
          cases hf : σ.field ty f with
          | none => rw [hf] at hw; cases hw
          | some e =>
            obtain ⟨i, el1⟩ := e
            rw [hf] at hw
            exact go (.sel n) (.field f) [i] el1 _ q (by simp only [partStep, labelAt_spec hn])
              (by simp only [ObservationStep.part, hf, Option.map_some]) hq hw
    | payload vn f =>
      simp only [concrete, Label.ofStep, Option.bind_some] at hc
      cases hn : labelAt L (.payload vn f) with
      | none => rw [hn] at hc; cases hc
      | some n =>
        cases hq : concrete L val rest with
        | none => rw [hn, hq] at hc; cases hc
        | some q =>
          rw [hn, hq] at hc
          cases hc
          simp only [walkPath] at hw
          cases hv : σ.variants ty with
          | none => rw [hv] at hw; cases hw
          | some vs =>
            cases hf : σ.payloadField ty vn f with
            | none => rw [hv, hf] at hw; cases hw
            | some e =>
              obtain ⟨i, el1⟩ := e
              rw [hv, hf] at hw
              dsimp only at hw
              split at hw
              · next ht =>
                refine go (.sel n) (.payload vn f) [i] el1 _ q (by simp only [partStep, labelAt_spec hn]) ?_ hq hw
                simp only [ObservationStep.part, hv, hf, ht, ↓reduceIte]
              · cases hw
    | index x =>
      simp only [concrete] at hc
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hc
      simp only [walkPath] at hw
      cases he : σ.element ty with
      | none => rw [he] at hw; cases hw
      | some el1 =>
        cases hz : idx x with
        | none => rw [he, hz] at hw; cases hw
        | some z =>
          rw [he, hz] at hw
          dsimp only at hw
          cases hk : σ.slot ty w z with
          | none => rw [hk] at hw; cases hw
          | some k =>
            rw [hk] at hw
            exact go (.sub (val x)) (.index z) _ el1 _ q (by rw [hidx x z hz]; rfl)
              (by simp only [ObservationStep.part, he, hk]) hq hw

end Kernel.ObligationProblem
