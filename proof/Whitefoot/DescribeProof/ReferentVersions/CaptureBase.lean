module

public import Whitefoot.DescribeStatements.References
public import Whitefoot.StateProof.Header.Places
public import Whitefoot.StateProof.Selections

/-! # Reading a captured parameter at its referent type [REF-3] -/

@[expose] public section

namespace Kernel.ReferentVersions

open StateProof

variable {σ : StateSetting} {d : FormalReads} {a : ArrivalAt σ} {c : Held} {ty : σ.Ty}

/-- What a captured place holds has the type of the parameter's referent. -/
theorem there_typed {p : Place} (held : captureTyped σ ty d.mode a.entry p c = true)
    (there : ReferentThere σ a.store ty c) : ReadBase σ ty (captureContents a.store c) d.mode.isSome := by
  cases c with
  | owned => cases held
  | ref =>
    simp only [captureTyped, Bool.and_eq_true] at held
    obtain ⟨_, eq, typed⟩ := there
    cases mode : d.mode with
    | some => rw [mode] at held; cases held.1.1
    | none =>
      intro y value
      cases eq.symm.trans value
      exact (Bool.and_eq_true_iff.mp typed).2
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true] at held
    rw [held.1.1.1.1]
    obtain ⟨_, _, _, _, el, elem, each⟩ := there
    refine ⟨el, projectRange a.store es, elem, rfl, ?_⟩
    intro i y value
    rw [projectRange_get] at value
    obtain ⟨q, slot, actual⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨_, same, typed⟩ := each q (List.mem_of_getElem? slot)
    cases same.symm.trans actual
    exact (Bool.and_eq_true_iff.mp typed).2

/-- A captured element has a value, even if its type and the length
of the run are the only information available to the caller. -/
def FilledSlots (h : Held) (x : Option Owned) : Prop :=
  ∀ b es ks, h = .range b es ks → ∀ (i : Nat) p, es[i]? = some p →
    ∀ w, x = some w → (w.at? [i]).isSome = true

theorem filled_capture {s : Store} {h : Held} {ty : σ.Ty} {mode : Option RangeMode} {p : Place}
    (hc : captureTyped σ ty mode s p h = true) : FilledSlots h (captureContents s h) := by
  intro b es ks eq i q slot w val
  subst h
  change some (projectRange s es) = some w at val
  cases val
  simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at hc
  obtain ⟨_, _, _, each⟩ := hc
  obtain ⟨_, _, hw, _⟩ := each q (List.mem_of_getElem? slot)
  rw [projectRange_get, slot]
  change (ownedAt s q).isSome = true
  rw [hw]
  rfl

/-- A path in the version paired with the physical location selected
by an entry of the ownership row. -/
def CutPath (e : RowEntry) (h : Held) (r : Path) (p : Place) : Prop :=
  match h with
  | .ref z _ => r = e.path.below ∧ p = z.below r
  | .range _ es _ => e.path.steps = [] ∧ ∃ i, r = [i] ∧ es[i]? = some p
  | .owned _ => False

def AgreesAt (s : Store) (e : RowEntry) (h : Held) (x : Option Owned) : Prop :=
  ∀ r z, CutPath e h r z → x.bind (·.at? r) = ownedAt s z

variable {row : List RowEntry} {h : Held}

/-- Both paths continue from the same cut by the same suffix. This
requires a cut at or above the window, even for an operation on length. -/
def BelowCut (row : List RowEntry) (d : FormalReads) (h : Held) (p : Place) (q : Path) : Prop :=
  ∃ e ∈ row, e.cat = .writes ∧ e.path.param = d.parameter ∧
    ∃ cut z tail, CutPath e h cut z ∧ q = cut ++ tail ∧ p = z.below tail

theorem BelowCut.window {s : Store} {w : Option Owned} {p : Place} {q : Path}
    (below : BelowCut row d h p q)
    (agrees : ∀ e ∈ row, e.cat = .writes → e.path.param = d.parameter → AgreesAt s e h w) :
    w.bind (·.at? q) = ownedAt s p := by
  obtain ⟨e, mem, cat, param, cut, z, tail, path, rfl, rfl⟩ := below
  rw [HeaderPlaces.bind_at_append, agrees e mem cat param cut z path]
  exact (ownedAt_suffix s z tail).symm

end Kernel.ReferentVersions
