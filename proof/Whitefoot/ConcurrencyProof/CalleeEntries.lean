module

public import Whitefoot.ConcurrencyProof.OwedPoints
public import Whitefoot.ReaderTexts
public import Whitefoot.SourceRowsProof.Operands

/-!
# The functions a source's calls enter

Each call of a source's row enters a function of the source at its first point, which
owes no join, or a supplied definition, which is none of the source's.
-/

@[expose] public section

namespace Kernel

open OwedJoins

namespace OwedRows

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}
  {g : SourceFn} {t s : Tree}

theorem fn_self {x : String} (h : src.fn? x = some g) : src.fn? g.name = some g := by
  have name : g.name = x := by simpa using List.find?_some h
  rw [name]
  exact h

theorem callOf_fn {e : Tree} {as : List (String × Tree)} (h : callOf prm src e = some (g, as)) :
    src.fn? g.name = some g := by
  unfold callOf at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
       cases eq
       exact fn_self found)

theorem spawnOf_fn {e : Tree} {as : List (String × Tree)} (h : spawnOf prm src e = some (g, as)) :
    src.fn? g.name = some g := by
  unfold spawnOf at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 h
       cases eq
       exact fn_self found)

theorem updateOf_fn {u : UpdateCall} (h : updateOf prm src s = some u) : src.fn? u.fn.name = some u.fn := by
  unfold updateOf at h
  split at h
  · rename_i found
    obtain ⟨e, _, call⟩ := Option.bind_eq_some_iff.1 found
    split at h
    · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact callOf_fn call
    · cases h
  · cases h

theorem entry_plain {body : List Tree} {pos : SPos} {ph : Nat} {ps : List Passed} {x : SPos}
    (arr : resumeAtWith body 8 [] 0 = some ((pos, ph), ps)) : ¬ Owed body pos 0 x := by
  intro owed
  rcases resume_lands _ true [] 0 _ rfl arr with h | ⟨h, t, r, at', start⟩ | ⟨h, _⟩
  · have h : ph = 0 := h
    subst h
    exact entry_owed arr owed
  · have h : ph = 5 := h
    subst h
    exact entry_owed arr (own_owed at' start)
  · have h : ph = 1 ∨ ph = 3 ∨ ph = 7 := h
    exact entry_owed arr ((owed_plain (by omega) (by omega)).2 owed)

theorem first_plain {body : List Tree} {x : SPos} : ¬ Owed body [0] 0 x := by
  rintro (outer | ⟨j, _, level⟩)
  · exact outer_nil outer
  · obtain ⟨k, _, lt, _⟩ := (atLevel_plain (by decide) (by decide)).1 level
    simp at lt

theorem entry_shape {e : SourcePt} {ps : List Passed} (h : entryWith g = (e, ps)) :
    e.fn = g.name ∧ e.phase = 0 ∧ e.caller = none ∧ ∀ x, ¬ Owed g.body e.pos 0 x := by
  unfold entryWith at h
  split at h
  · rename_i arr
    cases h
    exact ⟨rfl, rfl, rfl, fun x => entry_plain arr⟩
  · cases h
    exact ⟨rfl, rfl, rfl, fun x => first_plain⟩

/-- An instance whose definition is supplied enters it at the first point of a
function that is none of the source's. -/
abbrev Supplies (src : Source) (t : CallTarget) : Prop :=
  ∀ entry, t.kind = .supplied entry → entry.caller = none ∧ entry.phase = 0 ∧ src.fn? entry.fn = none

/-- The only reader property needed to follow control through supplied
definitions. The remaining reader conditions concern diagnostics and hosts. -/
structure TargetEntries (prm : RowParams) (src : Source) : Prop where
  supplied : ∀ caller at_ t entry, prm.target caller at_ = some t → t.kind = .supplied entry →
    entry.caller = none ∧ entry.phase = 0 ∧ src.fn? entry.fn = none

namespace TargetEntries

theorem instance_supplies (texts : TargetEntries prm src) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : Supplies src t := by
  obtain ⟨at_, given⟩ := instanceOf?_target h
  exact fun entry kind => texts.supplied _ _ _ _ given kind

theorem bound_supplies (texts : TargetEntries prm src) {caller : String} {marked : Option String} {o : Option Tree}
    {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : Supplies src t := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 h
  exact instance_supplies texts found

theorem update_supplies (texts : TargetEntries prm src) {caller : String} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : Supplies src u.target := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i found
    obtain ⟨e, _, found⟩ := Option.bind_eq_some_iff.1 found
    split at h
    · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact instance_supplies texts found
    · cases h
  · cases h

end TargetEntries

theorem instance_supplies (texts : ReaderTexts prm src) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : Supplies src t :=
  TargetEntries.instance_supplies ⟨texts.supplied⟩ h

theorem bound_supplies (texts : ReaderTexts prm src) {caller : String} {marked : Option String} {o : Option Tree}
    {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : Supplies src t :=
  TargetEntries.bound_supplies ⟨texts.supplied⟩ h

theorem update_supplies (texts : ReaderTexts prm src) {caller : String} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : Supplies src u.target :=
  TargetEntries.update_supplies ⟨texts.supplied⟩ h

/-- A call's row enters the callee at its first point and resumes as given. -/
theorem callRow_ends_at {Q : Control SourcePt → Prop} {as : List (String × Tree)} {dests : List Place}
    {resume : Option SourcePt}
    (h : ∀ e ps args r, entryWith g = (e, ps) → resume = some r → Q (.call e args dests r)) :
    RowFinishes Q (callRow (fun q _ => q) prm src act scope fuel g as dests resume) := by
  cases entry : entryWith g with
  | mk e ps =>
    unfold callRow
    apply RowFinishes.of_withArgs
    intro args
    cases resume with
    | none => exact .outside _
    | some r =>
      simp only [entry]
      exact .finish _ (h e ps _ r entry rfl)

end OwedRows

end Kernel
