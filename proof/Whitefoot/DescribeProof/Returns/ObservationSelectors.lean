import Whitefoot.DescribeProof.Returns.ObservationPaths

/-!
# Where a returned observation lies relative to its static cut

A failed field or a payload tag stops above the cut. Subscripts, window
parts and their layout queries follow the cut even when the selected
positions changed. A measure can also read auxiliary layout words.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.CallWrites

variable {σ : StateSetting} {ty : σ.Ty} {o : ObservationPath} {steps : List RowStep}
  {idx : String → Option Int} {base : Path} {w : Option Owned} {part : ObservedPart}

/-- The only descriptor outside the cut that needs a separate comparison
is a support word at a measure step. Keep its actual path and query. -/
def MeasureSupportAt (σ : StateSetting) (cut : Path) (part : ObservedPart) : Prop :=
  ∃ pre i t a m j rest, cut = pre ++ [i] ∧ (j :: rest) ∈ σ.layoutSupport t a (.measure m) ∧
    part.path = pre ++ (j :: rest) ∧ j ≠ Layout.slots ∧ j ≠ Layout.len ∧ j ≠ i ∧
    part.descriptor = true ∧ part.lookup = none

theorem CutAt.locate (cut : CutAt σ ty o steps)
    (mem : part ∈ observePath σ idx o base ty w false) :
    base ++ steps.map RowStep.part <+: part.path ∨
      (part.path <+: base ++ steps.map RowStep.part ∧ part.prefixOnly = true ∧ part.lookup = none) ∨
      MeasureSupportAt σ (base ++ steps.map RowStep.part) part := by
  induction cut generalizing base w with
  | stop => exact .inl (by simpa using observe_prefix idx _ _ _ _ part mem)
  | field atField _ ih =>
    rw [step_field idx _ _ _ _ _ _ _ _ atField] at mem
    split at mem
    · simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using ih mem
    · rw [List.mem_singleton] at mem
      subst part
      exact .inr (.inl ⟨⟨_, rfl⟩, rfl, rfl⟩)
  | @payload t v _ _ _ _ _ _ atField _ ih =>
    rw [step_payload, List.mem_cons] at mem
    rcases mem with eq | mem
    · subst part
      exact .inr (.inl ⟨⟨_, rfl⟩, rfl, rfl⟩)
    cases variants : σ.variants t with
    | none => simp [variants] at mem
    | some vs =>
      simp only [variants, atField] at mem
      split at mem
      · simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using ih mem
      · cases mem
  | @measure t m i tail word words =>
    rw [step_measure, List.mem_append, List.mem_singleton] at mem
    rcases mem with dep | eq
    · cases w with
      | none => cases dep
      | some a =>
        simp only [layoutWords, Bool.false_eq_true, ↓reduceIte, List.mem_map] at dep
        obtain ⟨q, member, rfl⟩ := dep
        change q ∈ (σ.measurePath t a m).toList ++ σ.layoutSupport t a (.measure m) at member
        rcases List.mem_append.mp member with atWord | extra
        · have eq := word a q (Option.mem_toList.mp atWord)
          subst q
          exact .inl (List.prefix_refl _)
        · obtain ⟨j, rest, rfl, slot, len⟩ := words a (.measure m) q member
          by_cases same : j = i
          · subst j
            left
            change base ++ [i] <+: base ++ (i :: rest)
            exact ⟨rest, by simp⟩
          have other : j ≠ Layout.len := by
            intro eq
            rcases len eq with lookup | ⟨_, bad⟩ | ⟨name, tag, backed⟩
            · cases lookup
            · cases bad
            · cases tag
              exact same (List.cons.inj (word a _ backed)).1
          exact .inr (.inr ⟨base, i, t, a, m, j, rest, rfl, extra, rfl, slot, other, same, rfl, rfl⟩)
    · subst part
      cases w with
      | none => exact .inr (.inl ⟨by change base ++ [] <+: base ++ [i]; rw [List.append_nil]; exact ⟨_, rfl⟩, rfl, rfl⟩)
      | some a =>
        dsimp only [Option.bind_some]
        cases found : σ.measurePath t a m with
        | none => exact .inr (.inl ⟨by change base ++ [] <+: base ++ [i]; rw [List.append_nil]; exact ⟨_, rfl⟩, rfl, rfl⟩)
        | some q =>
          have eq := word a q found
          subst q
          exact .inl (List.prefix_refl _)

/-- The contents at a cut suffice for every returned suffix. At an
earlier stop only the shapes along the path to the cut are needed. -/
theorem ObservationAgreement.at_cut {row : List RowEntry} {s : Store} {r : String} {d : FormalReads}
    {p : Place} {ks : List Place} {x : Option Owned} {e : RowEntry}
    (agree : ObservationAgreement row s r d (.ref p ks) x)
    (tracked : Tracked row (fun _ => False) r d)
    (member : e ∈ row) (param : e.path.param = d.parameter)
    (cut : CutAt σ ty o e.path.steps) (mem : part ∈ observePath σ idx o [] ty w false)
    (extra : MeasureSupportAt σ e.path.below part → StateProof.CallWrites.Alike x (ownedAt s p) part) :
    StateProof.CallWrites.Alike x (ownedAt s p) part := by
  obtain ⟨value, shapes⟩ := agree tracked e (fun _ _ _ _ => member) param
  have path : CutPath e (.ref p ks) e.path.below (p.below e.path.below) := ⟨rfl, rfl⟩
  have where_ := cut.locate mem
  rw [List.nil_append] at where_
  rcases where_ with below | ⟨above, mark, plain⟩ | aux
  · exact value.alike path (shapes p ks rfl) below
  · refine ⟨fun y pre _ => value.shapes path (shapes p ks rfl) (List.prefix_refl _) y (pre.trans above),
      fun _ bad => absurd mark (by simp [bad]), fun _ _ bad => ?_⟩
    rw [plain] at bad
    cases bad
  · exact extra aux

end Kernel.ReferentVersions
