module

public import Whitefoot.StateProof.Header.Slots

/-! # Replaying a state's path in the ownership store (REF-1) -/

@[expose] public section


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
    exact ih a r _ ((owned_below ha part).trans hv) hw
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
          (last := (w.at? (σ.slotsPath ty)).any fun (a : Owned) => decide (k < a.partCount)) tail ha
          (fun _ _ _ a b => ih ht rest a b) found


variable {q : Place} {ks : List Place}

theorem Spine.under (law : Slots σ tc own) (sp : Spine σ tc own ty ss ps)
    (follows : Follows memo val ((ps.flatMap StepR.syms).zip ss.subscripts))
    (bases : Bases σ tc own s rt (contentIndex memo) p ty ss)
    (found : selectedPlace σ s (contentIndex memo) ty (.ref p ks) ss = some q) :
    Walk tc val s rt (.one p) ps q := by
  unfold selectedPlace at found
  dsimp only at found
  split at found
  · next empty =>
    cases found
    obtain rfl := List.isEmpty_iff.mp empty
    cases sp
    exact .done
  · cases ha : ownedAt s p with
    | none => rw [ha] at found; cases found
    | some a =>
      rw [ha] at found
      cases hr : walkPath σ (contentIndex memo) a ty ss with
      | none => simp [hr] at found
      | some pair =>
        obtain ⟨r, t⟩ := pair
        simp only [Option.bind_eq_bind, Option.bind_some, hr] at found
        cases found
        exact sp.physical law follows bases ha hr

/-- A captured range has its own ordered list. Only the selected
element needs the descriptor facts for the remaining path. -/
def StartBases (σ : StateSetting) (tc : TypeCells T) (own : σ.Ty → Option T)
    (s : Store) (rt : Root → Option T) (idx : String → Option Int)
    (ty : σ.Ty) (ss : SPath) : Sel → Prop
  | .one a => Bases σ tc own s rt idx a ty ss
  | .elems base es => ∀ x rest el b z a, ss = .index x :: rest → σ.element ty = some el →
      own ty = some b → idx x = some z → es[z.toNat]? = some a →
      (∃ t, RowEdit.storageAt tc s rt base = some t ∧ tc.elem t = tc.elem b ∧
        tc.keyed t = (tc.entryView b).isSome) ∧ Bases σ tc own s rt idx a el rest

theorem Spine.fromCapture {start : Sel} (law : Slots σ tc own) (sp : Spine σ tc own ty ss ps)
    (follows : Follows memo val ((ps.flatMap StepR.syms).zip ss.subscripts))
    (bases : StartBases σ tc own s rt (contentIndex memo) ty ss start)
    (found : selectedPlace σ s (contentIndex memo) ty (start.capture ks) ss = some q) :
    Walk tc val s rt start ps q := by
  cases start with
  | one p => exact sp.under (ks := ks) law follows bases found
  | elems base es =>
    cases sp with
    | nil | field | payload => contradiction
    | @index _ el b i x rest tail hb he _ _ pair =>
      cases hz : contentIndex memo x with
      | none => simp [Sel.capture, selectedPlace, hz] at found
      | some z =>
        by_cases low : 0 ≤ z
        · cases ha : es[z.toNat]? with
          | none => simp [Sel.capture, selectedPlace, hz, low, guard, he, derefStep, ha] at found
          | some a =>
            have under : selectedPlace σ s (contentIndex memo) el (.ref a) rest = some q := by
              simpa [Sel.capture, selectedPlace, hz, low, guard, he, derefStep, ha] using found
            obtain ⟨⟨t, storage, elem, keyed⟩, next⟩ := bases x rest el b z a rfl he hb hz ha
            obtain ⟨hi, ht⟩ := unpair (i := i) (is_ := tail.flatMap StepR.syms)
              (xs := rest.subscripts) (val := val) follows hz
            have bound := List.getElem?_eq_some_iff.mp ha
            refine .step rfl ?_ ?_ rfl ?_ (pair.under law ht next under)
            · simp [selStep, hi, ha]
            · simp [Sel.stepBound, Sel.len?, hi, bound.choose]
            · simp [RowEdit.slotBase, StepR.baseTy?, storage, elem, keyed]
        · simp [Sel.capture, selectedPlace, hz, low, guard, StateProof.option_failure] at found

end Kernel.HeaderPaths
