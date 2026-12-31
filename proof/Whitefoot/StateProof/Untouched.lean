module

public import Whitefoot.StateProof.Basics
public import Whitefoot.CoverCheck

/-!
# Piece 12 of part L8's proofs: a step of another source (#1649)

`UntouchedKeepsCovered`: a step that leaves the store as it was at the
places a state reads through its roots (`coverPlaces`), and every named
constant, keeps the arrival covered under the same valuation, whatever it
does to the rest of the store and to the history. A valuation's contents
read no store, so only two comparisons read the changed one: each root's
agreement, which reads an ordinary root's place or the places of a formal's
capture, and the clauses, which are stable in a well-formed state and so
read only named constants (`factsHold_of_agreement`,
`carriedHold_of_agreement`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

/-- Stores that agree at the places a reference holds give it one content. -/
theorem captureContents_agree {s t : Store} :
    ∀ h : Held, (∀ q ∈ heldPlaces h, s.get? q = t.get? q) → captureContents s h = captureContents t h
  | .owned _, _ => rfl
  | .ref p _, hq => by
    have hp : s.get? p = t.get? p := hq p (List.mem_singleton.2 rfl)
    simp only [captureContents, ownedAt, hp]
  | .range _ es _, hq => by
    have hm : es.map (ownedAt s) = es.map (ownedAt t) :=
      List.map_congr_left fun q hqs => by simp only [ownedAt, hq q hqs]
    simp only [captureContents, projectRange, projectSlots, hm]

variable {σ : StateSetting}

/-- A formal's agreement reads the store at the point only at the places of
the capture its state gives it. -/
theorem formalAgreement_agree (st : State σ) (d : FormalReads) (memo : List (String × Option Held))
    (entry now now' : Store) (root ver : String) (p : Place)
    (hc : ∀ h, contentIn memo d.capture = some h → captureContents now h = captureContents now' h) :
    formalAgreement st d memo entry now root ver p = formalAgreement st d memo entry now' root ver p := by
  unfold formalAgreement
  dsimp only
  cases hm : contentIn memo d.capture with
  | none => rfl
  | some h =>
    have hs := hc h hm
    cases st.tyOf (entryVerName root) with
    | none => rfl
    | some ty =>
      cases st.tyOf ver with
      | none => rfl
      | some current => simp only [hs]

/-- A root agrees with a later store that holds what the earlier one held at
the places the state reads through the root. -/
theorem rootAgreement_untouched {st : State σ} {v : SValuation} {a : ArrivalAt σ} {now : Store}
    {r : String × String} {p : Place} (hr : r ∈ st.roots) (hp : a.place r.1 = some p)
    (hq : ∀ q ∈ coverPlaces σ st v a, a.store.get? q = now.get? q)
    (h : RootAgreement st (evalAll σ v st) a.entry a.store r.1 r.2 p) :
    RootAgreement st (evalAll σ v st) a.entry now r.1 r.2 p := by
  unfold RootAgreement at h ⊢
  cases hf : st.formal? r.1 with
  | none =>
    have hmem : p ∈ coverPlaces σ st v a := by
      unfold coverPlaces
      exact List.mem_flatMap.2 ⟨r, hr, by simp [hf, hp]⟩
    simp only [hf] at h
    simp only [← hq p hmem]
    exact h
  | some d =>
    simp only [hf] at h
    show formalAgreement st d (evalAll σ v st) a.entry now r.1 r.2 p = true
    rw [← formalAgreement_agree st d (evalAll σ v st) a.entry a.store now r.1 r.2 p]
    · exact h
    · intro c hc
      refine captureContents_agree c fun q hqc => hq q ?_
      unfold coverPlaces
      exact List.mem_flatMap.2 ⟨r, hr, by simp [hf, hc, hqc]⟩

end StateProof

open StateProof

theorem untouchedKeepsCovered : UntouchedKeepsCovered := by
  intro σ st a a' v _ hw hcov hcar hentry hplace htook hun
  obtain ⟨hvt, hvp, hch, hroots, hfacts⟩ := hcov
  have hq : ∀ q ∈ coverPlaces σ st v a, a.store.get? q = a'.store.get? q := fun q hqm =>
    sameHeld_eq (List.all_eq_true.1 hun.1 q hqm)
  have he : ConstantsKept σ.toRelSetting a.entry a'.entry := by
    rw [hentry]
    exact fun _ _ _ _ => rfl
  refine ⟨⟨hvt.trans htook.symm, hvp.trans hplace.symm, hch, fun r hr => ?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, hag⟩ := hroots r hr
    refine ⟨p, by rw [hplace]; exact hp, ?_⟩
    rw [hentry]
    exact rootAgreement_untouched hr hp hq hag
  · exact factsHold_of_agreement hw (fun _ _ => rfl) (fun _ _ h => h) he hun.2 hfacts
  · exact carriedHold_of_agreement hw hw (fun _ h => h) (fun _ h => h) (fun _ _ => rfl) he hun.2 hcar

end Kernel
