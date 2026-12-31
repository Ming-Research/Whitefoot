module

public import Whitefoot.DescribeProof.LedPaths
public import Whitefoot.DescribeProof.LedParts

/-!
# Part selection from one observation (part L8, #2191)

A whole observation can end above the step. Otherwise the step is
itself observed, even when the row entry goes on below it.
-/

@[expose] public section


namespace Kernel.LedAlike

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-- The observation after the enclosing path names the whole value or
starts with the step that selects the part. -/
def NamesNext (idx : String → Option Int) (s : SStep) : ObservationPath → Prop
  | [] => True
  | r :: _ => SameStep idx r s

theorem part_at_head {idx i : String → Option Int} {s : SStep} {t : ObservationPath}
    {base : Path} {ty : σ.Ty} {x y : Owned} (next_ : NamesNext idx s t) (ready : t.head? ≠ some .missing)
    (same : observePath σ i t base ty (some x) false = observePath σ i t base ty (some y) false) :
    PartAlike σ idx ty x y s := by
  cases t with
  | nil =>
    rw [within_named same]
    exact PartAlike.refl _ _
  | cons r tail =>
    cases r <;> cases s <;> simp only [NamesNext, SameStep] at next_
    · exact PartAlike.field _ _ _
    · next vn f _ _ =>
      obtain ⟨rfl, rfl⟩ := next_
      show ObservationStep.part σ x ty (.payload vn f) = ObservationStep.part σ y ty (.payload vn f)
      cases variants : σ.variants ty with
      | none => simp only [ObservationStep.part, variants]
      | some vs =>
        cases field : σ.payloadField ty vn f with
        | none => simp only [ObservationStep.part, variants, field]
        | some pair =>
          obtain ⟨k, el⟩ := pair
          exact PartAlike.payload (idx := idx) (payload_named variants field same) vn f
    · next z name =>
      cases element : σ.element ty with
      | none =>
        unfold PartAlike
        rw [part_index, part_index, element]
        rfl
      | some el =>
        apply PartAlike.index
        intro z' offset
        cases next_.symm.trans offset
        exact subscript_named element same
    · exact absurd rfl ready

/-- A typed observation, or one specialized to concrete steps with no
missing position, determines the part at the end of two walks. -/
theorem part_below {idx i : String → Option Int} {s : SStep} {o t : ObservationPath} {front : SPath}
    {base q : Path} {ty u : σ.Ty} {X V x y : Owned}
    (span : Spans idx t o front) (next_ : NamesNext idx s t)
    (clean : (.missing ∉ o ∧ t.head? ≠ some .missing) ∨
      ∀ part ∈ observePath σ i (o ++ t) base ty (some X) false, part.typed = true)
    (same : observePath σ i (o ++ t) base ty (some X) false =
      observePath σ i (o ++ t) base ty (some V) false)
    (walkX : walkPath σ idx X ty front = some (q, u)) (walkV : walkPath σ idx V ty front = some (q, u))
    (atX : X.at? q = some x) (atV : V.at? q = some y) : PartAlike σ idx u y x s := by
  obtain ⟨equal, ready⟩ := same_down span clean same walkX walkV atX atV
  exact part_at_head next_ ready equal.symm

/-- Discharge the first subscript using the projection of the store
in capture order. Only the walks below it use ordinary storage paths. -/
theorem part_in_run {idx i : String → Option Int} {s : SStep} {o t : ObservationPath} {front : SPath}
    {q : Path} {ty el u : σ.Ty} {P V X W x y : Owned} {name : String} {z : Int}
    (span : Spans idx t o (.index name :: front)) (next_ : NamesNext idx s t)
    (clean : (.missing ∉ o ∧ t.head? ≠ some .missing) ∨
      ∀ part ∈ observePath σ i (o ++ t) [] ty (some P) true, part.typed = true)
    (same : observePath σ i (o ++ t) [] ty (some P) true =
      observePath σ i (o ++ t) [] ty (some V) true)
    (element : σ.element ty = some el) (offset : idx name = some z) (low : 0 ≤ z)
    (inside : z.toNat < P.partCount) (first : P.at? [z.toNat] = some X) (held : V.at? [z.toNat] = some W)
    (walkX : walkPath σ idx X el front = some (q, u)) (walkW : walkPath σ idx W el front = some (q, u))
    (atX : X.at? q = some x) (atW : W.at? q = some y) : PartAlike σ idx u y x s := by
  cases span with
  | whole _ empty =>
    subst t
    rw [List.nil_append, observe_elements i [] ty el P element, observe_elements i [] ty el V element] at same
    have count := congrArg List.length same
    simp only [List.length_map, List.length_range] at count
    have room : z.toNat < V.partCount := by omega
    have one := congrArg (fun l => (l[z.toNat]?).map ObservedPart.value) same
    simp only [List.getElem?_map, List.getElem?_range inside, List.getElem?_range room, Option.map_some,
      Option.some.injEq, first, held] at one
    subst W
    cases atX.symm.trans atW
    exact PartAlike.refl _ _
  | @cons r _ rest _ step tail =>
    rw [List.cons_append] at clean same
    cases r <;> simp only [SameStep] at step
    · cases offset.symm.trans step
      rw [observe_slot i z _ [] ty el P element, ite_eq_left ⟨low, inside⟩] at same clean
      rw [observe_slot i z _ [] ty el V element] at same
      by_cases room : 0 ≤ z ∧ z.toNat < V.partCount
      · rw [ite_eq_left room] at same
        dsimp only at same clean
        rw [first] at same clean
        rw [held] at same
        exact part_below tail next_
          (clean.imp (fun out => ⟨fun h => out.1 (List.mem_cons_of_mem _ h), out.2⟩)
            fun typed p h => typed p (List.mem_cons_of_mem _ h))
          (List.cons.inj same).2 walkX walkW atX atW
      · rw [ite_eq_right room] at same
        exact nomatch congrArg ObservedPart.number (List.cons.inj same).1
    · rcases clean with clean | typed
      · exact absurd List.mem_cons_self clean.1
      · rw [observe_missing] at typed
        exact nomatch typed _ List.mem_cons_self

end Kernel.LedAlike
