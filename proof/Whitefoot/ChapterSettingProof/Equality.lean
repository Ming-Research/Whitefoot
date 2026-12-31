module

public import Whitefoot.ChapterSettingProof.Occupied
public import Whitefoot.ChapterSettingProof.Bounds

/-! # Equality from all the active integer and variant observations -/

@[expose] public section


namespace Kernel.ChapterInput

variable {I : ChapterInput}

private theorem child_reads {σ : StateSetting} {t u : σ.Ty} {a b x y : Owned} {i : Nat}
    (domain : EqualityDomain σ t) (reads : EqualityReads σ t a b)
    (step : TypeStep σ a.tag? t [i] u) (left : a.at? [i] = some x) (right : b.at? [i] = some y)
    (none_ : σ.element t = none) (entry : σ.entry t = none) :
    EqualityDomain σ u ∧ EqualityReads σ u x y := by
  obtain ⟨s, extend⟩ : ∃ s : SStep, ∀ q : SPath,
      SPath.subscripts (s :: q) = q.subscripts ∧ pathTy σ t (s :: q) = pathTy σ u q ∧
      walkPath σ (fun _ => none) a t (s :: q) =
        (walkPath σ (fun _ => none) x u q).map (fun z => (i :: z.1, z.2)) := by
    generalize eq : [i] = path at step
    cases step with
    | field f j v h =>
      cases eq
      exact ⟨.field f, fun q => by simp [SPath.subscripts, pathTy, walkPath, h, left]⟩
    | payload vn f vs j v names field present idx =>
      cases eq
      exact ⟨.payload vn f, fun q => by
        simp [SPath.subscripts, pathTy, walkPath, names, field, left, present, idx]⟩
    | slot k v h => rw [none_] at h; cases h
    | entry k v h => rw [entry] at h; cases h
  constructor
  · intro q v no path
    exact domain (s :: q) v ((extend q).1.trans no) ((extend q).2.1.trans path)
  · intro q p v w z no path first second
    apply reads (s :: q) ([i] ++ p) v w z ((extend q).1.trans no)
    · rw [(extend q).2.2, path]; rfl
    · rw [ov_at?_append, left]; exact first
    · rw [ov_at?_append, right]; exact second

private theorem compare_parts {F G : Ty → Owned → List Path → Bool} {ts : List Ty} {xs ys : Parts}
    {start : Nat} (left : partsFitF F [] start ts xs = true) (right : partsFitF G [] start ts ys = true)
    (each : ∀ i t x y, ts[i]? = some t → xs.get? i = some (some x) → ys.get? i = some (some y) →
      F t x [] = true → G t y [] = true → eqValue x y = true) : eqParts xs ys = true := by
  induction ts generalizing xs ys start with
  | nil => cases xs <;> cases ys <;> first | rfl | (cases left; done) | cases right
  | cons t ts ih =>
    cases xs with
    | full x xs =>
      cases ys with
      | full y ys =>
        have l : (F t x [] && partsFitF F [] (start+1) ts xs) = true := left
        have r : (G t y [] && partsFitF G [] (start+1) ts ys) = true := right
        rw [Bool.and_eq_true] at l r
        refine Bool.and_eq_true_iff.mpr ⟨each 0 t x y rfl rfl rfl l.1 r.1, ih l.2 r.2 ?_⟩
        intro i u a b
        exact each (i+1) u a b
      | _ => cases right
    | _ => cases left

private theorem variants_present (plain : I.StructsPlain) {t : Ty} (some_ : I.cells.variants t ≠ []) :
    (I.variants (.owned t)).isSome = true := by
  have listed : L3.payloadTypes I.inv t ≠ [] := some_
  cases t with
  | named id ts cs fs =>
    cases decl : I.inv.declOf (.named id ts cs fs) with
    | none => simp [L3.payloadTypes, decl] at listed
    | some d =>
      have found : I.inv.find? id = some d := decl
      cases parts : (rowOf I.inv (.named id ts cs fs)).parts with
      | fieldsOwned =>
        have empty := plain id d found (fields_struct parts found)
        have none_ : d.variantsByTag id = [] := by
          unfold Decl.variantsByTag
          split <;> simp [empty]
        simp [L3.payloadTypes, parts, decl, none_] at listed
      | payloadFieldsOwned => simp [variants, tagged, parts, found]
      | _ => simp [L3.payloadTypes, parts] at listed
  | _ =>
    unfold L3.payloadTypes at listed
    split at listed <;> first | contradiction | simp at listed

private theorem fit_typed {n : Nat} {t : Ty} {a : Owned} (h : fitsF I.cells n t a [] = true) :
    I.typed a (.owned t) = true :=
  FitEdit.fits_fuel (tc := I.cells) (t := t) (v := a) ⟨n, h⟩ (Nat.lt_succ_self _)

private theorem unit_value {a : Owned} (h : I.typed a (.owned .unit) = true) : a = .unit := by
  cases a with
  | unit => rfl
  | agg hp tag ps => cases (show true = false from fitsTy_agg_steps
      (show fitsTy I.cells .unit (.agg hp tag ps) = true from h))
  | _ => cases h

private theorem compare (L : I.Lawful) (n : Nat) {m : Nat} {t : Ty} {a b : Owned}
    (left : fitsF I.cells n t a [] = true) (right : fitsF I.cells m t b [] = true)
    (domain : EqualityDomain I.chapterSetting (.owned t))
    (reads : EqualityReads I.chapterSetting (.owned t) a b) : eqValue a b = true := by
  induction n generalizing m t a b with
  | zero => cases left
  | succ n ih =>
    cases m with
    | zero => cases right
    | succ m =>
      have root := reads [] [] _ a b rfl rfl (StateProof.Writes.at_nil _) (StateProof.Writes.at_nil _)
      have node : ((decideEq I.inv [] t && (I.element (.owned t)).isNone) &&
          (!I.cells.handle t && !I.cells.keySet t && !I.cells.cell t &&
           ((I.cells.elem t).map MT.owned).isNone)) = true := domain [] _ rfl rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at node
      obtain ⟨⟨eq, no⟩, ⟨⟨nh, nk⟩, nc⟩, mapped⟩ := node
      have el : I.cells.elem t = none := by
        cases h : I.cells.elem t with
        | none => rfl
        | some v => rw [h] at mapped; cases mapped
      have entry : I.chapterSetting.entry (.owned t) = none := by
        show I.entry (.owned t) = none
        simp [entry, el]
      have typed := fit_typed left
      cases a with
      | int bits sign z =>
        have proper := proper_of_typed typed
        simp only [ChapterInput.proper] at proper
        obtain rfl := (Ty.beq_iff _ _).mp (Bool.and_eq_true_iff.mp proper).1
        obtain ⟨z', rfl, _⟩ := int_value (fit_typed right)
        have same : some z = some z' := root.2 (by cases sign <;> rfl)
        cases same
        simp [eqValue]
      | unit =>
        have proper := proper_of_typed typed
        obtain rfl := (Ty.beq_iff _ _).mp (show (t == Ty.unit) = true from proper)
        obtain rfl := unit_value (fit_typed right)
        rfl
      | float w x =>
        have proper := proper_of_typed typed
        simp only [ChapterInput.proper] at proper
        obtain rfl := (Ty.beq_iff _ _).mp (Bool.and_eq_true_iff.mp proper).1
        have never : decideEq I.inv [] (.float w) = false := by
          have local_ : eqLocal I.inv [] (.float w) = false := by
            have cell : (rowOf I.inv (.float w)).eq = .no := by
              unfold rowOf
              split <;> first | contradiction | rfl
            simp [eqLocal, cell]
          show (!(!eqLocal I.inv [] (.float w) || false)) = false
          rw [local_]
          rfl
        rw [never] at eq
        cases eq
      | keyed _ => cases left
      | handle _ => exact absurd (show I.cells.handle t = true from left) (by rw [nh]; decide)
      | agg hp tag xs =>
        have np := (Bool.or_eq_false_iff.mp (fitsTy_agg_steps (tc := I.cells) (t := t) typed)).1
        obtain ⟨hp', tag', ys, rfl⟩ := FitEdit.agg_of_fit np nh right
        have agree (ts : List Ty) (l : partsFitF (fitsF I.cells n) [] 0 ts xs = true)
            (r : partsFitF (fitsF I.cells m) [] 0 ts ys = true)
            (step : ∀ i v, ts[i]? = some v → partMode v = some (.owned v) →
              TypeStep I.chapterSetting (some tag) (.owned t) [i] (.owned v)) : eqParts xs ys = true := by
          apply compare_parts l r
          intro i v x y at_ hx hy fx fy
          have mode : partMode v = some (.owned v) := by
            have nr := typed_no_run (fit_typed fx)
            cases v <;> first | rfl | cases nr
          have child := child_reads domain reads (step i v at_ mode)
            (x := x) (y := y) (by simp [Owned.at?, hx]) (by simp [Owned.at?, hy]) no entry
          exact ih fx fy child.1 child.2
        simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
          el, nk, Bool.and_eq_true] at left right
        have lf := (Bool.and_eq_true_iff.mp left.1.2.2).1
        have rf := (Bool.and_eq_true_iff.mp right.1.2.2).1
        have l := left.2
        have r := right.2
        cases vs : I.cells.variants t with
        | nil =>
          simp [flagsFit, el, nc, nk, vs] at lf rf
          simp only [vs] at l r
          have result := agree _ l r (fun _ _ h mode => field_step L np vs h mode)
          simp [eqValue, lf.1.2, rf.1.2, lf.2, rf.2, result]
        | cons u us =>
          have some_ : I.cells.variants t ≠ [] := by rw [vs]; simp
          have same : some tag = some tag' := root.1 (variants_present L.plain some_)
          cases same
          simp only [vs, Bool.and_eq_true, Bool.not_eq_true'] at l r
          cases at_ : (u :: us)[tag]? with
          | none => rw [at_] at l; cases l.2
          | some ts =>
            rw [at_] at l r
            have held : (I.cells.variants t)[tag]? = some ts := by rw [vs, at_]
            have result := agree ts l.2 r.2 (fun _ _ h mode => payload_step L L.plain held h mode)
            simp [eqValue, l.1, r.1, result]

theorem equal_values (L : I.Lawful) : EqualValues I.chapterSetting := by
  intro ty a b left right domain reads
  cases ty with
  | owned t => exact compare L (a.size + 1) (m := b.size + 1) (t := t) left right domain reads
  | _ => cases left

end Kernel.ChapterInput
