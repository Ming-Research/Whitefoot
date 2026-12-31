module

public import Whitefoot.DescribeProof.Returns.Lengths
public import Whitefoot.ObligationProblem.WindowProof

/-! # Window positions on a return path

For a nonempty walk that forms a range, the endpoint covers the base,
even when the range holds no elements. Once the slot still selects the
same position, both lengths admit the offset.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WaysKept

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store} {tg : RefTarget}
  {p : Place} {a : Owned} {el tp ty : σ.Ty} {path : SPath} {r : Path}

private theorem selected_walk {idx : String → Option Int} {parent : Held} {full : SPath}
    (start : WalkStart σ idx ty parent full p el path) (ne : path ≠ [])
    (here : ownedAt s p = some a) (walk : walkPath σ idx a el path = some (r, tp)) :
    full.isEmpty = false ∧ selectedPlace σ s idx ty parent full = some (p.below r) := by
  have nonempty : path.isEmpty = false := by cases path <;> simp_all
  cases start with
  | ref => exact ⟨nonempty, by simp [selectedPlace, nonempty, here, walk, Place.below]⟩
  | range b es ks i rest z u q index pos elem get =>
    exact ⟨rfl, by simp [selectedPlace, index, pos, guard, elem, derefStep, get, nonempty, here, walk, Place.below]⟩

theorem range_walk_base {b : RunBase} {es ks : List Place}
    (target : targetAt σ st v s tg (.range b es ks) ty = true)
    (origin : WalkOrigin st v tg p el path) (ne : path ≠ [])
    (here : ownedAt s p = some a)
    (walk : walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp)) :
    (p.below r).covers b.toPlace = true := by
  obtain ⟨_, _, _, source, start⟩ := origin
  cases source with
  | root root ver baseTy parent hp hr hv ht hb =>
    obtain ⟨nonempty, selected⟩ := selected_walk start ne here walk
    simp [targetAt, hp, hr, hv, ht, hb, nonempty, selected] at target
    exact StateProof.leadsTo_covers target.2.1.1.2
  | element source below sourceTy parent cap _ _ =>
    unfold targetAt at target
    simp only [cap, Capture.isRun, Capture.mode?, Option.isSome_none, Bool.false_and] at target
    repeat split at target <;> try contradiction

/-- Recover the bound in each store from its own successful lookup.
A shorter window therefore cannot have crossed this offset. -/
theorem length_of_slot (laws : StateLaws σ) {c d : Owned} {z : Int} {k : Nat}
    (element : (σ.element ty).isSome = true)
    (before : σ.slot ty c z = some k) (after : σ.slot ty d z = some k)
    (trace : History) (i : Nat) (q : Place) : LengthChange σ trace i q ty c d z := by
  obtain ⟨_, he⟩ := Option.isSome_iff_exists.mp element
  obtain ⟨n, old, _, lo⟩ := ObligationProblem.slot_within laws he before
  obtain ⟨m, new, _, hi⟩ := ObligationProblem.slot_within laws he after
  exact .inr ⟨n, m, old, new, lo, fun lost => False.elim (Int.not_le.mpr hi lost)⟩

/-- A changed lookup word meets an actual listed write in this valuation. -/
theorem changed_word {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {b : BodyReturn R src m prior} {D : Place → Prop} {a2 : ArrivalAt (R.setting src)}
    (restored : b.Restores D a2) (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {c d : Owned} {word : Path} (left : ownedAt b.a1.store p = some c) (right : ownedAt a2.store p = some d)
    (diff : c.at? word ≠ d.at? word) :
    ∃ x ∈ callPlaces (R.setting src) b.state b.info v b.a1.store, x.2.overlaps (p.below word) = true := by
  apply Classical.byContradiction
  intro no
  have kept := (restored.taken v hv cov).outside (p.below word) fun x hx hit => no ⟨x, hx, hit⟩
  rw [CallFill.below (StateProof.ownedAt_get left), CallFill.below (StateProof.ownedAt_get right)] at kept
  cases x : c.at? word <;> cases y : d.at? word <;> simp_all

end Kernel.DescribeProof.Returns
