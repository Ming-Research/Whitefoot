module

public import Whitefoot.DescribeProof.Returns.ObservationAddress
public import Whitefoot.DescribeProof.Returns.ObservationSubtree

/-!
# A successful ordinary write beside a descriptor

Follow the static part only while it covers the window. As soon as
the path leaves the window's ancestors, its typed address suffices.
This avoids requiring the layout of an unrelated subtree to persist.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.PlacesAgree StateProof.CallWrites

inductive ActiveSteps (s : Store) : Place → List RowStep → Prop
  | stop {p} : ActiveSteps s p []
  | field {p i steps} : (ownedAt s p).isSome = true → ActiveSteps s (p.below [i]) steps →
      ActiveSteps s p (.field i :: steps)
  | payload {p tag i steps} : (ownedAt s p).bind Owned.tag? = some tag → ActiveSteps s (p.below [i]) steps →
      ActiveSteps s p (.payload tag i :: steps)

variable {T : Type} {tc : TypeCells T} {σ : StateSetting} {ty : σ.Ty} {o : ObservationPath}
  {steps : List RowStep} {s now : Store} {p c : Place} {b t u : T} {j : Nat} {rt : Root → Option T}

/-- The tag used by a successful terminal selection is the tag of
the resolved declaration. A supporting tag read cannot witness a write. -/
theorem active_steps {idx key : String → Option Int} {val : Valuation} {part : ObservedPart} {base : Path}
    (seen : RegionReads.Seen σ tc (RegionReads.Shaped tc) key val ty o (steps.map RowStep.toStepR))
    (plain : ∀ i, StepR.measure i ∉ steps.map (RowStep.toStepR (Ty := T)))
    (mem : part ∈ observePath σ idx o base ty (ownedAt now p) false)
    (terminal : part.support = false) : ActiveSteps now p steps := by
  induction steps generalizing ty o base p with
  | nil => exact .stop
  | cons step steps ih =>
    have more : ∀ i, StepR.measure i ∉ steps.map (RowStep.toStepR (Ty := T)) :=
      fun i h => plain i (List.mem_cons_of_mem _ h)
    cases step with
    | measure i => exact (plain i List.mem_cons_self).elim
    | field i =>
      change RegionReads.Seen _ _ _ _ _ _ _ (.field i :: _) at seen
      cases seen with
      | field atField tail =>
        rw [step_field idx _ _ _ _ _ _ _ _ atField] at mem
        split at mem
        · rename_i present
          refine .field present (ih tail more (base := base ++ [i]) ?_)
          rw [show ownedAt now (p.below [i]) = _ from ownedAt_suffix now p [i]]
          exact mem
        · rw [List.mem_singleton] at mem
          subst part
          cases terminal
    | payload tag i =>
      change RegionReads.Seen _ _ _ _ _ _ _ (.payload tag i :: _) at seen
      cases seen with
      | payload variants index atField tail =>
        rw [step_payload, List.mem_cons] at mem
        rcases mem with eq | mem
        · subst part
          cases terminal
        simp only [variants, atField, index] at mem
        split at mem
        · rename_i active
          refine .payload (beq_iff_eq.mp (Bool.and_eq_true_iff.mp active).2).symm
            (ih tail more (base := base ++ [i]) ?_)
          rw [show ownedAt now (p.below [i]) = _ from ownedAt_suffix now p [i]]
          exact mem
        · cases mem

theorem ActiveSteps.spares {suffix : List (StepR T)}
    (active : ActiveSteps now p steps)
    (typed : RegionReads.PathTyped tc t (steps.map RowStep.toStepR ++ suffix))
    (addr : RowEdit.addressTy tc s rt p = some t) (fit : FitsBelow tc s rt p)
    (window : RowEdit.addressTy tc s rt c = some b) (elem : tc.elem b = some u) (slot : j ≠ Layout.slots)
    (same : ∀ q : Place, p.covers q = true → q.covers c = true → (ownedAt now q).map Owned.shape = (ownedAt s q).map Owned.shape)
    (off : (p.below (steps.map RowStep.part)).covers c = false) :
    (p.below (steps.map RowStep.part)).overlaps (c.below [j]) = false := by
  induction active generalizing t with
  | @stop p =>
    have miss : p.covers c = false := by simpa [Place.below] using off
    simpa [Place.below] using typed_spares_support window elem slot miss addr
  | @field p i tail present _ ih =>
    cases over : p.covers c with
    | false =>
      exact ov_apart_of_covers (typed_spares_support window elem slot over addr)
        (ov_covers_below p _) (ov_covers_refl _)
    | true =>
      change RegionReads.PathTyped tc t (.field i :: (tail.map RowStep.toStepR ++ suffix)) at typed
      generalize ht : tail.map (RowStep.toStepR (Ty := T)) ++ suffix = ts at typed
      cases typed with
      | many _ _ _ impossible => cases impossible
      | @field _ a _ _ plain none variants field more =>
        subst ts
        obtain ⟨x, eq⟩ := Option.isSome_iff_exists.mp present
        have shapes := same p (ov_covers_refl p) over
        rw [eq] at shapes
        obtain ⟨v, held, _⟩ := Option.map_eq_some_iff.mp shapes.symm
        obtain ⟨_, good⟩ := fit _ _ _ (ov_covers_refl p) addr held
        have tagged := TypedPath.tagged_of_fit plain good
        have target : partTy tc t v i = some a := by
          cases v <;> try cases tagged
          simpa only [partTy, variants] using field
        have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain none target)
        simp only [List.map_cons, RowStep.part] at off ⊢
        rw [← List.singleton_append, ← below_twice] at off ⊢
        exact ih more child (fun _ _ _ h => fit _ _ _ (ov_covers_trans (ov_covers_below p _) h))
          (fun _ h => same _ (ov_covers_trans (ov_covers_below p _) h)) off
  | @payload p tag i tail present _ ih =>
    cases over : p.covers c with
    | false =>
      exact ov_apart_of_covers (typed_spares_support window elem slot over addr)
        (ov_covers_below p _) (ov_covers_refl _)
    | true =>
      change RegionReads.PathTyped tc t (.payload tag i :: (tail.map RowStep.toStepR ++ suffix)) at typed
      generalize ht : tail.map (RowStep.toStepR (Ty := T)) ++ suffix = ts at typed
      cases typed with
      | many _ _ _ impossible => cases impossible
      | @payload _ a _ _ fs _ plain none variant field more =>
        subst ts
        obtain ⟨x, eq, hx⟩ := Option.bind_eq_some_iff.mp present
        have shapes := same p (ov_covers_refl p) over
        rw [eq] at shapes
        obtain ⟨v, held, parts⟩ := Option.map_eq_some_iff.mp shapes.symm
        have tagged := (shape_parts parts).1.trans hx
        have target : partTy tc t v i = some a := by
          cases v <;> try cases tagged
          cases vs : tc.variants t with
          | nil => rw [vs] at variant; cases variant
          | cons =>
            rw [vs] at variant
            simp only [partTy, vs, variant, Option.getD_some]
            exact field
        have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain none target)
        simp only [List.map_cons, RowStep.part] at off ⊢
        rw [← List.singleton_append, ← below_twice] at off ⊢
        exact ih more child (fun _ _ _ h => fit _ _ _ (ov_covers_trans (ov_covers_below p _) h))
          (fun _ h => same _ (ov_covers_trans (ov_covers_below p _) h)) off

open DescribeProof

/-- Identify the cut of the actual write, retaining the successful
payload checks and the type of the original parameter. For a range
the selected entry itself identifies the captured element. -/
theorem FnRow.edit_route {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy}
    (row : FnRow R w src g body) (h : DescribePremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {point : SPt} {st : State (R.setting src)}
    {pre post : List (Act (R.setting src))}
    (listed : (point, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (name : point.fn = g.name) {a : ArrivalAt (R.setting src)} {act : ActId}
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty} {cap : Held} {base dest : Place}
    (formal : (st.applyAll pre).formal? r = some d) (version : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) (capture : a.capture d = some cap)
    (held : captureTyped (R.setting src) ty d.mode a.entry base cap = true)
    (saved : a.entry.root? (.binding act (entryName d.parameter)) = some cap)
    (attr : attributedWrite (st.applyAll pre) a r dest true = true) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧ UnderEntry a.entry act e dest ∧
      ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧
        ∀ p ks, cap = .ref p ks → ActiveSteps a.store p e.path.steps ∧
          ∃ suffix, RegionReads.PathTyped (R.cells src) t ((e.path.place (Ty := R.BodyTy)).steps ++ suffix) := by
  letI := R.bodyTypes src
  obtain ⟨i, j, fn, b, n, o, node, code, view, same⟩ := row
  obtain ⟨t, param, signature⟩ := listed_at_entry h.static hg listed name node code view formal version type
  obtain ⟨region, member, plain, part, mem, terminal, z, physical, above⟩ :=
    attributed_selection formal capture version type attr
  let eval := frozenIndex (st.applyAll pre) a.entry (a.inputs d) d
  let idx := fun x => eval (.name x)
  obtain ⟨e, he, writes, root, cut, _, route⟩ := signature_route same signature held member eval
  refine ⟨e, he, writes, root, under_entry (idx := idx) (w := captureContents a.store cap)
    (by rw [root]; exact saved) cut mem terminal physical above, t, param, ?_⟩
  rintro p ks rfl
  have mode : d.mode = none := by
    cases mode : d.mode with
    | none => rfl
    | some => simp [captureTyped, mode] at held
  obtain ⟨seen, _, typed, ⟨tail, rfl⟩, noMeasure⟩ := route mode
  refine ⟨active_steps (steps := e.path.steps) (base := []) (idx := idx) seen ?_ mem terminal, tail, typed⟩
  exact fun k hk => noMeasure (by simpa using plain) k (List.mem_append_left _ hk)

end Kernel.ReferentVersions
