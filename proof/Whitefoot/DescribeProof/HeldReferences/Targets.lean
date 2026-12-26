import Whitefoot.DescribeProof.HeldReferences.Kept

/-!
# A target that stays selected as the store changes

What `targetAt` reads of the store is where the target's path leads, where the path a part
extends leads, and whether the array of a run holds a value, which
is no place that a reference to one place names. A change that keeps these keeps the
target selected (`targetAt_moved`).
-/

namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof

variable {σ : StateSetting}

/-- The place that a reference's target leads to or above: its own, or the array of its
run. -/
def anchors : Held → List Place
  | .owned _ => []
  | .ref q _ => [q]
  | .range b _ _ => [b.toPlace]

theorem targetAt_moved {st : State σ} {v : SValuation} {s s' : Store} {tg : RefTarget} {h : Held} {target : σ.Ty}
    (path : ∀ p ver baseTy parent q0 x, v.place tg.root = some p → st.rootVer tg.root = some ver →
      st.tyOf ver = some baseTy → parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent →
      tg.path ≠ [] → selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path = some q0 →
      x ∈ anchors h → q0.covers x = true →
      selectedPlace σ s' (contentIndex (evalAll σ v st)) baseTy parent tg.path = some q0)
    (below : ∀ par way sourceTy g q ks, tg.capture = .element par way → (st.tyOf par).bind σ.referent = some sourceTy →
      contentIn (evalAll σ v st) par = some g → h = .ref q ks →
      selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy g way = some q →
      selectedPlace σ s' (contentIndex (evalAll σ v st)) sourceTy g way = some q)
    (array : ∀ b : Place, (∃ x ∈ anchors h, b.covers x = true) → (∀ q ks, h = .ref q ks → b ≠ q) →
      (ownedAt s b).isSome = true →
      (ownedAt s' b).isSome = true)
    (at_ : targetAt σ st v s tg h target = true) : targetAt σ st v s' tg h target = true := by
  unfold targetAt at at_ ⊢
  cases hp : v.place tg.root with
  | none => simp [hp] at at_
  | some p =>
  cases hr : st.rootVer tg.root with
  | none => simp [hp, hr] at at_
  | some ver =>
  cases hv : st.isVer ver with
  | false => simp [hp, hr, hv] at at_
  | true =>
  cases hty : st.tyOf ver with
  | none => simp [hp, hr, hv, hty] at at_
  | some baseTy =>
  cases hb : parentIn (evalAll σ v st) (st.projectionOf tg.root) p with
  | none => simp [hp, hr, hv, hty, hb] at at_
  | some parent =>
  have known : ∀ (f : Place → Bool) x, x ∈ anchors h → (∀ q0, f q0 = true → q0.covers x = true) →
      (if tg.path.isEmpty then some p
        else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any f = true →
      (if tg.path.isEmpty then some p
        else selectedPlace σ s' (contentIndex (evalAll σ v st)) baseTy parent tg.path).any f = true := by
    intro f x mem down found
    by_cases e : tg.path.isEmpty = true
    · rw [ite_eq_left e] at found ⊢
      exact found
    · rw [ite_eq_right e] at found ⊢
      cases sel : selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path with
      | none => rw [sel] at found; cases found
      | some q0 =>
        rw [sel] at found
        rw [path p ver baseTy parent q0 x hp hr hty hb (fun none_ => e (List.isEmpty_iff.2 none_)) sel mem
          (down q0 found)]
        exact found
  -- What is asked of a run, whose array is `b`.
  have runs : ∀ (b : Place) (es : List Place) (ty : σ.Ty) x, x ∈ anchors h → b.covers x = true →
      (∀ q ks, h = .ref q ks → b ≠ q) →
      (decide es.Nodup && (σ.element ty).isSome &&
        (if tg.path.isEmpty then some p
          else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
        ((st.projectionOf tg.root).isSome || (ownedAt s b).isSome) &&
        es.all fun q => b.covers q && (tg.path.isEmpty || (st.projectionOf tg.root).isNone) &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true →
      (decide es.Nodup && (σ.element ty).isSome &&
        (if tg.path.isEmpty then some p
          else selectedPlace σ s' (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
        ((st.projectionOf tg.root).isSome || (ownedAt s' b).isSome) &&
        es.all fun q => b.covers q && (tg.path.isEmpty || (st.projectionOf tg.root).isNone) &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true := by
    intro b es ty x mem over off found
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at found ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := found
    refine ⟨⟨⟨h1, known _ x mem (fun q0 to_ => covers_through (leadsTo_covers to_) over) h2⟩, ?_⟩, h4⟩
    rcases Bool.or_eq_true_iff.1 h3 with one | one
    · rw [one, Bool.true_or]
    · rw [array b ⟨x, mem, over⟩ off one, Bool.or_true]
  cases h with
  | owned _ => simp [hp, hr, hv, hty, hb] at at_
  | ref q ks =>
    have mem : q ∈ anchors (.ref q ks) := List.mem_cons_self
    by_cases hpl : tg.capture = .plain
    · have was : ((pathTy σ baseTy tg.path).any (σ.sameTy target) &&
          selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path == some q) = true := by
        simpa [hp, hr, hv, hty, hb, hpl] using at_
      have now : ((pathTy σ baseTy tg.path).any (σ.sameTy target) &&
          selectedPlace σ s' (contentIndex (evalAll σ v st)) baseTy parent tg.path == some q) = true := by
        rw [Bool.and_eq_true, beq_iff_eq] at was ⊢
        refine ⟨was.1, ?_⟩
        by_cases e : tg.path = []
        · rw [e] at was ⊢
          cases parent with
          | ref _ _ => exact was.2
          | owned _ => simp [selectedPlace] at was
          | range _ _ _ => simp [selectedPlace] at was
        · exact path p ver baseTy parent q q hp hr hty hb e was.2 mem (covers_self q)
      simpa [hp, hr, hv, hty, hb, hpl] using now
    cases hsv : tg.capture.isSaved with
    | true =>
      have was : (!tg.capture.isRun &&
          (if tg.path.isEmpty then some p
            else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q) &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true := by
        simpa [hp, hr, hv, hty, hb, hpl, hsv] using at_
      have now : (!tg.capture.isRun &&
          (if tg.path.isEmpty then some p
            else selectedPlace σ s' (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q) &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true] at was ⊢
        exact ⟨⟨was.1.1, known _ q mem (fun _ to_ => to_) was.1.2⟩, was.2⟩
      simpa [hp, hr, hv, hty, hb, hpl, hsv] using now
    | false =>
      cases hc : tg.capture with
      | plain => exact absurd hc hpl
      | saved _ => rw [hc] at hsv; cases hsv
      | element par way =>
        cases hrt : (st.tyOf par).bind σ.referent with
        | none => simp [hp, hr, hv, hty, hb, hc, hrt, Capture.isSaved] at at_
        | some sourceTy =>
        cases hg : contentIn (evalAll σ v st) par with
        | none => simp [hp, hr, hv, hty, hb, hc, hg, hrt, Capture.isSaved] at at_
        | some g =>
        rw [hc] at runs
        cases g with
        | owned _ => simp [hp, hr, hv, hty, hb, hc, hg, hrt, Capture.isSaved] at at_
        | ref q' ks' =>
          have was : ((pathTy σ sourceTy way).any (σ.sameTy target) &&
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy (.ref q' ks') way == some q &&
              ((if tg.path.isEmpty then some p
                else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q') &&
                ((st.rangeSource tg.root "").versionPath (some p) (some parent) q').isSome)) = true := by
            simpa [hp, hr, hv, hty, hb, hc, hg, hrt, Capture.isSaved] using at_
          have now : ((pathTy σ sourceTy way).any (σ.sameTy target) &&
              selectedPlace σ s' (contentIndex (evalAll σ v st)) sourceTy (.ref q' ks') way == some q &&
              ((if tg.path.isEmpty then some p
                else selectedPlace σ s' (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (·.covers q') &&
                ((st.rangeSource tg.root "").versionPath (some p) (some parent) q').isSome)) = true := by
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at was ⊢
            obtain ⟨⟨h1, h2⟩, h3, h4⟩ := was
            exact ⟨⟨h1, below par way sourceTy _ q ks hc hrt hg rfl h2⟩,
              known _ q mem (fun _ to_ => covers_through to_ (selected_covers h2)) h3, h4⟩
          simpa [hp, hr, hv, hty, hb, hc, hg, hrt, Capture.isSaved] using now
        | range b es ks' =>
          have was : ((pathTy σ sourceTy way).any (σ.sameTy target) &&
              selectedPlace σ s (contentIndex (evalAll σ v st)) sourceTy (.range b es ks') way == some q &&
              ((decide es.Nodup && (σ.element sourceTy).isSome &&
                (if tg.path.isEmpty then some p
                  else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any
                    ((Capture.element par way).leadsTo · b) &&
                ((st.projectionOf tg.root).isSome || (ownedAt s b).isSome) &&
                es.all fun q => b.covers q && (tg.path.isEmpty || (st.projectionOf tg.root).isNone) &&
                  ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) &&
                b.toPlace != q)) = true := by
            simp [hp, hr, hv, hty, hb, hc, hg, hrt, Capture.isSaved] at at_ ⊢
            exact at_
          have now : ((pathTy σ sourceTy way).any (σ.sameTy target) &&
              selectedPlace σ s' (contentIndex (evalAll σ v st)) sourceTy (.range b es ks') way == some q &&
              ((decide es.Nodup && (σ.element sourceTy).isSome &&
                (if tg.path.isEmpty then some p
                  else selectedPlace σ s' (contentIndex (evalAll σ v st)) baseTy parent tg.path).any
                    ((Capture.element par way).leadsTo · b) &&
                ((st.projectionOf tg.root).isSome || (ownedAt s' b).isSome) &&
                es.all fun q => b.covers q && (tg.path.isEmpty || (st.projectionOf tg.root).isNone) &&
                  ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome) &&
                b.toPlace != q)) = true := by
            rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true (_ && _) (b.toPlace != q), beq_iff_eq] at was ⊢
            obtain ⟨⟨h1, h2⟩, h3, h4⟩ := was
            obtain ⟨y, one, over⟩ := source_covers h2
            obtain ⟨el, _, one⟩ := List.mem_flatMap.1 one
            obtain ⟨e, among, eq⟩ := List.mem_map.1 one
            subst eq
            have inside := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h3).2 e among
            rw [Bool.and_eq_true, Bool.and_eq_true] at inside
            exact ⟨⟨h1, below par way sourceTy _ q ks hc hrt hg rfl h2⟩,
              runs b es sourceTy q mem (covers_through inside.1.1 over)
                (fun q' ks0 same eq => by cases same; exact bne_iff_ne.1 h4 eq) h3, h4⟩
          simp [hv, hty, hb, hg, hrt] at now ⊢
          exact now
      | _ => simp [hp, hr, hv, hty, hb, hc, Capture.isSaved] at at_
  | range b es ks =>
    have was : (tg.capture.isRun && (decide es.Nodup && (σ.element target).isSome &&
        (if tg.path.isEmpty then some p
          else selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent tg.path).any (tg.capture.leadsTo · b) &&
        ((st.projectionOf tg.root).isSome || (ownedAt s b).isSome) &&
        es.all fun q => b.covers q && (tg.path.isEmpty || (st.projectionOf tg.root).isNone) &&
          ((st.rangeSource tg.root "").versionPath (some p) (some parent) q).isSome)) = true := by
      simp [hp, hr, hv, hty, hb] at at_ ⊢
      exact at_
    have now := Bool.and_eq_true_iff.1 was
    have now := Bool.and_eq_true_iff.2 ⟨now.1, runs b es target b.toPlace List.mem_cons_self (covers_self _)
      (fun _ _ same => nomatch same) now.2⟩
    simp [hv, hty, hb] at now ⊢
    exact now

end HeldReferences
end DescribeProof
end Kernel
