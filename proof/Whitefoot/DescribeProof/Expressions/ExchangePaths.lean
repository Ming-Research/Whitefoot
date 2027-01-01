module

public import Whitefoot.DescribeProof.Expressions.ExchangeMiddle
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
public import Whitefoot.StateProof.Header.Places

/-!
# Two exchange operands below one version [OP-11]
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof StateProof.Writes ReferencesSelect

variable {σ : StateSetting}

/-- The parent of a slot remains an aggregate even if the slot itself
was just replaced. -/
theorem exchange_part {A B : Owned} {p q : Path} {x : Option Owned}
    (edit : A.setAt p x = some B) (safe : p <+: q → p = q) (ne : q ≠ [])
    (part : A.partAt q = true) : B.partAt q = true := by
  have off : ¬ p <+: q.dropLast := by
    intro pre
    have eq := safe (pre.trans (List.dropLast_prefix _))
    have le := pre.length_le
    rw [eq, List.length_dropLast] at le
    exact ne (List.length_eq_zero_iff.mp (by omega))
  have shape := shape_put edit off
  rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some] at shape
  unfold Owned.partAt at part ⊢
  obtain ⟨parent, clear⟩ := Bool.and_eq_true_iff.mp part
  refine Bool.and_eq_true_iff.mpr ⟨?_, HeaderPlaces.unmapped_set_below edit safe clear⟩
  split at parent
  · next flag tag ps eq =>
    rw [eq] at shape
    cases new : B.at? q.dropLast with
    | none => rw [new] at shape; cases shape
    | some w =>
      rw [new] at shape
      cases w <;> first | rfl | cases shape
  · cases parent

/-- A write whose address is computed by a plain path edits a part
reached by steps of the version's type. -/
theorem exchange_way {st T : State σ} {a : ArrivalAt σ} {z : SValuation}
    {root old : String} {ty : σ.Ty} {base p : Place} {path : Path} {y : Held}
    (change : Wrote st T a z root old ty base p path (some y))
    (plain : st.projectionOf root = none) (loc : z.place root = some base)
    {steps : SPath} (found : placeAtPath σ st z root steps = some p)
    (A : Owned) (content : contentIn (evalAll σ z st) old = some (.owned A)) :
    ∃ el, TypeLeads σ (tagsIn A) ty path el := by
  have lands := change.lands
  unfold Lands at lands
  rw [plain] at lands
  have atPath : p = base.below path := lands
  unfold placeAtPath at found
  rw [loc, change.rootVer, plain] at found
  cases steps with
  | nil =>
    have eq : base = p := Option.some.inj found
    have same : base.path ++ path = base.path ++ [] := by
      rw [List.append_nil]
      exact congrArg Place.path (eq.trans atPath).symm
    rw [List.append_cancel_left same]
    exact ⟨ty, .nil _ _⟩
  | cons step rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, content, change.oldTy] at found
    obtain ⟨⟨r, el⟩, walk, last⟩ := Option.bind_eq_some_iff.1 found
    dsimp only at last
    split at last
    · have eq : base.below r = base.below path := (Option.some.inj last).trans atPath
      have same : r = path := List.append_cancel_left (congrArg Place.path eq)
      rw [← same]
      exact ⟨el, leads_of_walk _ _ _ _ _ walk⟩
    · cases last

/-- The address at the end of a path is computed with the new version.
The write leaves every step of the walk its way, and the OP-11
comparison protects every strict ancestor. -/
theorem exchange_path_clear (laws : StateLaws σ) {st T : State σ} {a : ArrivalAt σ}
    {z : SValuation} {root old : String} {ty : σ.Ty} {base p q : Place} {path : Path} {y : Owned}
    (change : Wrote st T a z root old ty base p path (some (.owned y)))
    (plain : st.projectionOf root = none) (loc : z.place root = some base)
    (safe : p.covers q = true → p = q)
    {steps : SPath} (indices : ∀ x ∈ steps.subscripts, st.has x = true)
    (clear : ∀ A r t, contentIn (evalAll σ z st) old = some (.owned A) → q = base.below r →
      walkPath σ (contentIndex (evalAll σ z st)) A ty steps = some (r, t) → (path <+: r → path = r) →
      Clear σ (contentIndex (evalAll σ z st)) A ty steps path)
    (found : placeAtPath σ st z root steps = some q) : placeAtPath σ T z root steps = some q := by
  have index : intIn (evalAll σ z st) = contentIndex (evalAll σ z st) := funext (FormsProof.intIn_index _)
  obtain ⟨new, now⟩ := Option.isSome_iff_exists.1 (change.keeps root (by rw [change.rootVer]; rfl))
  obtain ⟨type, written⟩ := change.mine (root, new) (mem_of_lookup _ now) rfl
  dsimp only at type written
  have lands := change.lands
  unfold Lands at lands
  rw [plain] at lands
  have atPath : p = base.below path := lands
  unfold placeAtPath at found ⊢
  rw [loc, change.rootVer, plain] at found
  rw [loc, now, change.rooted.projectionOf, plain]
  cases steps with
  | nil => exact found
  | cons step rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, change.oldTy] at found
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, type]
    cases content : contentIn (evalAll σ z st) old with
    | none => rw [content] at found; cases found
    | some h =>
      rw [content] at found
      cases h with
      | owned A =>
        obtain ⟨⟨r, t⟩, walk, end_⟩ := Option.bind_eq_some_iff.1 found
        have ne := walk_ne_nil (p := step :: rest) (by simp) walk
        dsimp only at end_
        split at end_
        · next part =>
          cases end_
          have off : path <+: r → path = r := by
            intro pre
            have eq := safe (by
              rw [atPath]
              exact covers_iff.2 ⟨rfl, (List.prefix_append_right_inj base.path).2 pre⟩)
            rw [atPath] at eq
            exact List.append_cancel_left (congrArg Place.path eq)
          rcases written with ⟨empty, _⟩ | ⟨V, B, _, oldValue, value, edit⟩
          · exact False.elim (ne ((off (by rw [empty]; exact List.nil_prefix)).symm.trans empty))
          cases content.symm.trans oldValue
          rw [index] at walk
          have kept := walk_put laws (step :: rest) A B ty t path r (some y) (by intro e; cases e)
            (clear A r t content rfl walk off) edit walk
          have same : walkPath σ (intIn (evalAll σ z T)) B ty (step :: rest) = some (r, t) := by
            refine Eq.trans (walkPath_congr B ty (step :: rest) ?_) kept
            intro x mem
            rw [FormsProof.intIn_index]
            exact change.same.index (indices x mem)
          simp only [value, same, Option.bind_some, exchange_part edit off ne part, ↓reduceIte]
        · cases end_
      | _ => cases found

/-- The type of the first path protects the layout words used by the second. -/
theorem exchange_path_same (laws : StateLaws σ) {st T : State σ} {a : ArrivalAt σ}
    {z : SValuation} {root old : String} {ty : σ.Ty} {base p q : Place} {path : Path} {y : Owned}
    (change : Wrote st T a z root old ty base p path (some (.owned y)))
    (plain : st.projectionOf root = none) (loc : z.place root = some base)
    (way : ∀ A, contentIn (evalAll σ z st) old = some (.owned A) → ∃ el, TypeLeads σ (tagsIn A) ty path el)
    (safe : p.covers q = true → p = q)
    {steps : SPath} (indices : ∀ x ∈ steps.subscripts, st.has x = true)
    (found : placeAtPath σ st z root steps = some q) : placeAtPath σ T z root steps = some q :=
  exchange_path_clear laws change plain loc safe indices (fun A r t content _ walk off =>
    (way A content).elim fun el leads => clear_of_leads laws steps A ty el t path r leads walk off) found

end Kernel.DescribeProof
