import Whitefoot.StateProof.Basics

/-!
# Piece 8 of part L8's proofs: a loop's header (#901)

This file holds lemmas of the header's overlay, by which a header version
takes the places a loop writes from the header's own value [STATE-5]: an
overlay of a content on itself gives it back, and a pattern naming the whole
root gives the own value. `HeaderCoversEveryIteration` stays open: its proof
continues in the parts `research/investigations/spec-redesign/LEAN-L8.md`,
"Piece 8 split (item 901)", gives, each reading the lemmas of
`StateProof/Basics.lean` directly and the others' statements as premises.
-/

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## A header version over the content it overlays

A header version's content is the entering content with the places the loop
may write taken from the header's own value [STATE-5]. Where the own value is
the entering content itself, the overlay gives that content back: the base
case of a written root. -/

/-- Setting a part to what it holds leaves the parts as they are. -/
theorem set?_get? : ∀ (ps : Parts) (i : Nat) (x : Option Owned),
    ps.get? i = some x → ps.set? i x = some ps
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, 0, x, h => by
    simp only [Parts.get?, Option.some.injEq] at h
    subst h
    rfl
  | .full _ _, 0, x, h => by
    simp only [Parts.get?, Option.some.injEq] at h
    subst h
    rfl
  | .vacant r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_get? r i x h]
  | .full _ r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_get? r i x h]

/-- There is no part to set where there is no part to read. -/
theorem set?_none_of_get? : ∀ (ps : Parts) (i : Nat) (x : Option Owned),
    ps.get? i = none → ps.set? i x = none
  | .nil, _, _, _ => rfl
  | .vacant _, 0, _, h => by simp [Parts.get?] at h
  | .full _ _, 0, _, h => by simp [Parts.get?] at h
  | .vacant r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_none_of_get? r i x h]
  | .full _ r, i + 1, x, h => by
    simp only [Parts.get?] at h
    simp [Parts.set?, set?_none_of_get? r i x h]

/-- Writing at a place the value it holds there gives the value back. -/
theorem setAt_at_self : ∀ (q : Path) (o x : Owned), q ≠ [] → o.at? q = some x →
    o.setAt q (some x) = some o
  | [], _, _, hq, _ => absurd rfl hq
  | i :: rest, o, x, _, h => by
    cases o
    case agg hp tg ps =>
      cases hg : ps.get? i with
      | none => simp [Owned.at?, hg] at h
      | some c =>
        cases c with
        | none => simp [Owned.at?, hg] at h
        | some w =>
          cases rest with
          | nil =>
            simp only [Owned.at?, hg, Option.some.injEq] at h
            subst h
            simp [Owned.setAt, set?_get? ps i (some w) hg]
          | cons j tail =>
            simp only [Owned.at?, hg] at h
            have hw := setAt_at_self (j :: tail) w x (List.cons_ne_nil _ _) h
            simp [Owned.setAt, hg, hw, set?_get? ps i (some w) hg]
    all_goals simp [Owned.at?] at h

/-- Emptying a part that holds no value changes nothing, and so does
emptying a part a value does not have. -/
theorem setAt_vacant_self (o : Owned) (i : Nat) (h : o.at? [i] = none) :
    (o.setAt [i] none).getD o = o := by
  cases o
  case agg hp tg ps =>
    cases hg : ps.get? i with
    | none => simp [Owned.setAt, set?_none_of_get? ps i none hg]
    | some c =>
      cases c with
      | none => simp [Owned.setAt, set?_get? ps i none hg]
      | some w => simp [Owned.at?, hg] at h
  all_goals simp [Owned.setAt]

theorem overlayWith_self (k : Owned → Owned → Owned) (hk : ∀ a, k a a = a) :
    ∀ ps : Parts, Parts.overlayWith k ps ps = ps
  | .nil => rfl
  | .vacant r => by simp [Parts.overlayWith, overlayWith_self k hk r]
  | .full a r => by simp [Parts.overlayWith, hk, overlayWith_self k hk r]

theorem overlayPart_self (o : Owned) (i : Nat) (k : Owned → Owned → Owned)
    (hk : ∀ a, k a a = a) : overlayPart o o i k = o := by
  unfold overlayPart
  cases ha : o.at? [i] with
  | none => exact setAt_vacant_self o i ha
  | some a =>
    dsimp only
    rw [hk, setAt_at_self [i] o a (List.cons_ne_nil _ _) ha]
    rfl

theorem overlayAt_self : ∀ (pat : SPath) (projected : Bool) (o : Owned) (ty : σ.Ty),
    overlayAt σ projected o o ty pat = o
  | [], _, _, _ => by simp [overlayAt]
  | .field f :: rest, _, o, ty => by
    rw [overlayAt]
    cases hf : σ.field ty f with
    | none => rfl
    | some p =>
      obtain ⟨i, ty'⟩ := p
      exact overlayPart_self o i (fun a b => overlayAt σ false a b ty' rest)
        (fun a => overlayAt_self rest false a ty')
  | .payload vn f :: rest, _, o, ty => by
    rw [overlayAt]
    cases hf : σ.payloadField ty vn f with
    | none => rfl
    | some p =>
      obtain ⟨i, ty'⟩ := p
      exact overlayPart_self o i (fun a b => overlayAt σ false a b ty' rest)
        (fun a => overlayAt_self rest false a ty')
  | .index x :: rest, projected, o, ty => by
    rw [overlayAt]
    dsimp only
    generalize hpre : (if projected = true then [] else σ.slotsPath ty) = pre
    cases he : σ.element ty with
    | none => rfl
    | some ty' =>
      cases hp : o.at? pre with
      | none => rfl
      | some c =>
        cases c
        case agg hb tg ps =>
          dsimp only
          rw [overlayWith_self (fun a b => overlayAt σ false a b ty' rest)
            (fun a => overlayAt_self rest false a ty') ps]
          split
          · rename_i hempty
            have hnil : pre = [] := List.isEmpty_iff.mp hempty
            subst hnil
            simp only [Owned.at?, Option.some.injEq] at hp
            exact hp.symm
          · rename_i hne
            have hq : pre ≠ [] := by
              intro hnil
              subst hnil
              exact hne rfl
            rw [setAt_at_self pre o _ hq hp]
            rfl
        all_goals rfl

/-- The overlay of a content on itself is that content. -/
theorem headerOverlay_self (projected : Bool) (o : Owned) (ty : σ.Ty) (pats : List SPath) :
    headerOverlay σ projected o o ty pats = o := by
  unfold headerOverlay
  induction pats with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, overlayAt_self, ih]

/-- A pattern naming the whole root makes the overlay the later content: a
loop that writes the root whole may give it any content. -/
theorem headerOverlay_of_nil_mem (projected : Bool) (o x : Owned) (ty : σ.Ty) (pats : List SPath)
    (hmem : [] ∈ pats) : headerOverlay σ projected o x ty pats = x := by
  unfold headerOverlay
  induction pats generalizing o with
  | nil => cases hmem
  | cons p ps ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with hp | hp
    · subst hp
      have h0 : overlayAt σ projected o x ty [] = x := by simp [overlayAt]
      rw [h0]
      have hself := headerOverlay_self (σ := σ) projected x ty ps
      unfold headerOverlay at hself
      exact hself
    · exact ih (overlayAt σ projected o x ty p) hp

end StateProof
end Kernel
