import Whitefoot.StateProof.Header.Slots

/-! # Replaying a state's path in the ownership store (REF-1) -/

namespace Kernel.HeaderPaths
open StateProof.PlacesAgree

variable {σ : StateSetting} {T : Type} [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T}
  {rt : Root → Option T} {s : Store} {p : Place} {w : Owned} {ty u : σ.Ty}
  {ss : SPath} {ps : List (StepR T)} {memo : List (String × Option Held)} {val : Valuation}

/-- Typing and fit only at indexed storage along the state path.
No ownership steps, choice of symbols or final address enter this predicate. -/
def Bases (σ : StateSetting) (tc : TypeCells T) (own : σ.Ty → Option T)
    (s : Store) (rt : Root → Option T) (idx : String → Option Int) :
    Place → σ.Ty → SPath → Prop
  | _, _, [] => True
  | q, t, .field f :: rest => ∀ i el, σ.field t f = some (i, el) →
      Bases σ tc own s rt idx (q.below [i]) el rest
  | q, t, .payload v f :: rest => ∀ i el, σ.payloadField t v f = some (i, el) →
      Bases σ tc own s rt idx (q.below [i]) el rest
  | q, t, .index x :: rest => ∀ a b el z k, ownedAt s q = some a → own t = some b →
      σ.element t = some el → idx x = some z → σ.slot t a z = some k →
      Base σ tc s rt q a t b ∧ Bases σ tc own s rt idx (q.below (σ.toRelSetting.slotPath t k)) el rest

private theorem descend {idx : String → Option Int} {part q : Path} {last : Bool}
    (sp : Spine σ tc own ty ss ps) (ha : ownedAt s p = some w)
    (ih : ∀ a r t, ownedAt s (p.below part) = some a → walkPath σ idx a ty ss = some (r, t) →
      Walk tc val s rt (.one (p.below part)) ps ((p.below part).below r))
    (found : (match w.at? part with
      | some a => (walkPath σ idx a ty ss).map fun (r, t) => (part ++ r, t)
      | none => if ss.isEmpty && last then some (part, ty) else none) = some (q, u)) :
    Walk tc val s rt (.one (p.below part)) ps (p.below q) := by
  cases hv : w.at? part with
  | some a =>
    rw [hv] at found
    obtain ⟨⟨r, t⟩, hw, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    rw [← below_twice]
    exact ih a r t ((owned_below ha part).trans hv) hw
  | none =>
    rw [hv] at found
    dsimp only at found
    split at found
    · next ok =>
      cases found
      obtain rfl := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp ok).1
      cases sp
      exact .done
    · contradiction

theorem unpair {x : String} {i : Sym} {xs : List String} {is_ : List Sym} {z : Int}
    (h : Follows memo val ((i :: is_).zip (x :: xs))) (hz : contentIndex memo x = some z) :
    val i = z.toNat ∧ Follows memo val (is_.zip xs) :=
  ⟨h (i, x) List.mem_cons_self z hz, fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem Spine.physical (law : Slots σ tc own) (sp : Spine σ tc own ty ss ps)
    (follows : Follows memo val ((ps.flatMap StepR.syms).zip ss.subscripts))
    (bases : Bases σ tc own s rt (contentIndex memo) p ty ss)
    (ha : ownedAt s p = some w) {q : Path}
    (found : walkPath σ (contentIndex memo) w ty ss = some (q, u)) :
    Walk tc val s rt (.one p) ps (p.below q) := by
  induction sp generalizing p w q u with
  | nil =>
    rw [walkPath] at found
    cases found
    simpa [Place.below] using (Walk.done (tc := tc) (s := s) (rt := rt) (val := val) (p := p))
  | @field ty el f i ss ps hf tail ih =>
    rw [walkPath, hf] at found
    refine .step (y := .one (p.below [i])) rfl rfl rfl rfl rfl ?_
    exact descend (idx := contentIndex memo) (last := decide (i < w.partCount)) (u := u) tail ha
      (fun _ _ _ a b => ih follows (bases i el hf) a b) found
  | @payload ty el v f vs k i ss ps hv _ hf tail ih =>
    rw [walkPath, hv, hf] at found
    dsimp only at found
    split at found
    · refine .step (y := .one (p.below [i])) rfl rfl rfl rfl rfl ?_
      exact descend (idx := contentIndex memo) (last := decide (i < w.partCount)) (u := u) tail ha
        (fun _ _ _ a b => ih follows (bases i el hf) a b) found
    · contradiction
  | @index ty el b i x ss ps hb he _ _ tail ih =>
    rw [walkPath, he] at found
    cases hz : contentIndex memo x with
    | none => rw [hz] at found; contradiction
    | some z =>
      rw [hz] at found
      dsimp only at found
      cases hk : σ.slot ty w z with
      | none => rw [hk] at found; contradiction
      | some k =>
        rw [hk] at found
        obtain ⟨base, rest⟩ := bases w b el z k ha hb he hz hk
        obtain ⟨hi, ht⟩ := unpair (i := i) (is_ := ps.flatMap StepR.syms) (xs := ss.subscripts)
          (val := val) follows hz
        obtain ⟨move, bound, shape, typed⟩ := slotStep law hb ha base hk hi
        refine .step rfl move bound shape typed ?_
        exact descend (idx := contentIndex memo) (u := u)
          (last := (w.at? (σ.slotsPath ty)).any fun a => decide (k < a.partCount)) tail ha
          (fun _ _ _ a b => ih ht rest a b) found

end Kernel.HeaderPaths
