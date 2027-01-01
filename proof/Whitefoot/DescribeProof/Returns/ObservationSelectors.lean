module

public import Whitefoot.DescribeProof.Returns.BeforeCall
public import Whitefoot.DescribeProof.Returns.Shown
public import Whitefoot.DescribeProof.Returns.ObservationEdits

/-!
# Where a returned observation lies relative to its static cut

A failed field or a payload tag stops above the cut. Subscripts, window
parts and their layout queries follow the cut even when the selected
positions changed. A measure can also read auxiliary layout words.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.CallWrites

variable {σ : StateSetting} {ty : σ.Ty} {o : ObservationPath} {steps : List RowStep}
  {idx : String → Option Int} {base : Path} {w : Option Owned} {part : ObservedPart}

/-- A layout query actually reached beside the measured word. Each
payload on the way has the tag from the declaration in the observed value. -/
inductive MeasureSupportAt (σ : StateSetting) (part : ObservedPart) :
    Path → Option Owned → List RowStep → Prop
  | field {pre} {w : Option Owned} {i steps} : w.isSome = true →
      MeasureSupportAt σ part (pre ++ [i]) (w.bind fun a => a.at? [i]) steps →
      MeasureSupportAt σ part pre w (.field i :: steps)
  | payload {pre} {w : Option Owned} {v i steps} : w.bind Owned.tag? = some v →
      MeasureSupportAt σ part (pre ++ [i]) (w.bind fun a => a.at? [i]) steps →
      MeasureSupportAt σ part pre w (.payload v i :: steps)
  | measure {pre a i j rest} (t : σ.Ty) (m : String) :
      (j :: rest) ∈ σ.layoutSupport t a (.measure m) →
      part.path = pre ++ (j :: rest) → j ≠ Layout.slots → j ≠ Layout.len → j ≠ i →
      part.descriptor = true → part.lookup = none →
      MeasureSupportAt σ part pre (some a) [.measure i]

variable {T : Type} {tc : TypeCells T}

theorem locate_observation
    (seen : RegionReads.Seen σ tc (RegionReads.Shaped tc) (fun _ => some 0) (fun _ => 0) ty o
      (steps.map RowStep.toStepR))
    (mem : part ∈ observePath σ idx o base ty w false) :
    base ++ steps.map RowStep.part <+: part.path ∨
      (part.path <+: base ++ steps.map RowStep.part ∧ part.prefixOnly = true ∧ part.lookup = none) ∨
      MeasureSupportAt σ part base w steps := by
  induction steps generalizing ty o base w with
  | nil => exact .inl (by simpa using observe_prefix idx _ _ _ _ part mem)
  | cons step steps ih =>
    cases step with
    | field i =>
      change RegionReads.Seen _ _ _ _ _ _ _ (.field i :: _) at seen
      cases seen with
      | field atField tail =>
        rw [step_field idx _ _ _ _ _ _ _ _ atField] at mem
        split at mem
        · rename_i present
          rcases ih tail mem with under | above | support
          · exact .inl (by simpa [RowStep.part] using under)
          · exact .inr (.inl (by simpa [RowStep.part] using above))
          · exact .inr (.inr (.field present support))
        · rw [List.mem_singleton] at mem
          subst part
          exact .inr (.inl ⟨⟨_, rfl⟩, rfl, rfl⟩)
    | payload tag i =>
      change RegionReads.Seen _ _ _ _ _ _ _ (.payload tag i :: _) at seen
      cases seen with
      | payload variants index atField tail =>
        rw [step_payload, List.mem_cons] at mem
        rcases mem with eq | mem
        · subst part
          exact .inr (.inl ⟨⟨_, rfl⟩, rfl, rfl⟩)
        simp only [variants, atField, index] at mem
        split at mem
        · rename_i active
          rcases ih tail mem with under | above | support
          · exact .inl (by simpa [RowStep.part] using under)
          · exact .inr (.inl (by simpa [RowStep.part] using above))
          · exact .inr (.inr (.payload (beq_iff_eq.mp (Bool.and_eq_true_iff.mp active).2).symm support))
        · cases mem
    | measure i =>
      cases steps with
      | cons =>
        simp only [List.map_cons, RowStep.toStepR] at seen
        cases seen
      | nil =>
        change RegionReads.Seen _ _ _ _ _ _ _ [.measure i] at seen
        cases seen with
        | @measure _ m _ tail word words =>
          rw [step_measure, List.mem_append, List.mem_singleton] at mem
          rcases mem with dep | eq
          · cases w with
            | none => cases dep
            | some a =>
              simp only [layoutWords, Bool.false_eq_true, ↓reduceIte, List.mem_map] at dep
              obtain ⟨q, member, rfl⟩ := dep
              change q ∈ (σ.measurePath ty a m).toList ++ σ.layoutSupport ty a (.measure m) at member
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
                exact .inr (.inr (.measure ty m extra rfl slot other same rfl rfl))
          · subst part
            cases w with
            | none => exact .inr (.inl ⟨by change base ++ [] <+: base ++ [i]; rw [List.append_nil]; exact ⟨_, rfl⟩, rfl, rfl⟩)
            | some a =>
              dsimp only [Option.bind_some]
              cases found : σ.measurePath ty a m with
              | none => exact .inr (.inl ⟨by change base ++ [] <+: base ++ [i]; rw [List.append_nil]; exact ⟨_, rfl⟩, rfl, rfl⟩)
              | some q =>
                have eq := word a q found
                subst q
                exact .inl (List.prefix_refl _)

theorem ordinary_of_nodes {a b : Option Owned} {q : Path}
    (same : FollowsProof.nodeAt a q = FollowsProof.nodeAt b q) :
    ordinaryNode (a.bind (·.at? q)) = ordinaryNode (b.bind (·.at? q)) := by
  have project (w : Option Owned) : ordinaryNode (w.map Owned.node) = ordinaryNode w := by
    cases w with
    | none => rfl
    | some w => cases w <;> rfl
  exact (project _).symm.trans ((congrArg ordinaryNode same).trans (project _))

/-- At an earlier stop the nodes above the cut supply both the shapes
and the distinction between ordinary and keyed parents. -/
theorem ObservationAgreement.at_cut {row : List RowEntry} {s : Store} {r : String} {d : FormalReads}
    {p : Place} {ks : List Place} {x : Option Owned} {e : RowEntry}
    (agree : ObservationAgreement row s r d (.ref p ks) x)
    (tracked : WrittenByRow row d)
    (member : e ∈ row) (param : e.path.param = d.parameter)
    (seen : RegionReads.Seen σ tc (RegionReads.Shaped tc) (fun _ => some 0) (fun _ => 0) ty o
      (e.path.steps.map RowStep.toStepR)) (mem : part ∈ observePath σ idx o [] ty w false)
    (extra : MeasureSupportAt σ part [] w e.path.steps → StateProof.CallWrites.Alike x (ownedAt s p) part ∧
      x.all (·.unmapped part.path) = (ownedAt s p).all (·.unmapped part.path)) :
    StateProof.CallWrites.Alike x (ownedAt s p) part ∧
      x.all (·.unmapped part.path) = (ownedAt s p).all (·.unmapped part.path) := by
  obtain ⟨value, shapes⟩ := agree tracked e (fun _ _ _ _ => member) param
  have path : CutPath e (.ref p ks) e.path.below (p.below e.path.below) := ⟨rfl, rfl⟩
  have where_ := locate_observation seen mem
  rw [List.nil_append] at where_
  rcases where_ with below | ⟨above, mark, plain⟩ | aux
  · refine ⟨value.alike path (fun q pre ne => shape_of_nodes (shapes p ks rfl q pre ne)) below, ?_⟩
    exact DescribeProof.Returns.unmapped_below (cut := e.path.below)
      (value.below path (List.prefix_refl _)) (fun q pre ne => ordinary_of_nodes (shapes p ks rfl q pre ne)) below
  · refine ⟨?_, DescribeProof.Returns.unmapped_of_parents ?_⟩
    · refine ⟨fun y pre _ => value.shapes path (fun q pre ne => shape_of_nodes (shapes p ks rfl q pre ne))
        (List.prefix_refl _) y (pre.trans above), fun _ bad => absurd mark (by simp [bad]), fun _ _ bad => ?_⟩
      rw [plain] at bad
      cases bad
    intro q pre ne
    apply ordinary_of_nodes
    refine shapes p ks rfl q (pre.trans above) ?_
    intro eq
    exact ne (pre.eq_of_length (Nat.le_antisymm pre.length_le (by rw [eq]; exact above.length_le)))
  · exact extra aux

end Kernel.ReferentVersions
