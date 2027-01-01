module

public import Whitefoot.DescribeStatements.Common
public import Whitefoot.StateProof.AddedFacts

/-!
# The views a judgment reads, in two states that differ in their facts [STATE-3]

A judgment of a place's step reads the value before the step under a new name
(`baseView`), and where it asks the length, the value that has the length
(`lengthView`). Two states that differ in their facts alone give such views that
do so too, so a judgment has what it reads in the one exactly where it has it in
the other (`bindPlace_alike`, `lengthAt_alike`).
-/

@[expose] public section


namespace Kernel
namespace StateProof

variable {σ : StateSetting} {s t : State σ}

/-- The state where the value at the place is read. -/
def baseView (st : State σ) (p : ActPath) : State σ :=
  match p.base with
  | .root r => st.readPlace (st.unused "the base read") r p.path
  | .through ref => st.readThrough (st.unused "the base read") ref p.path

/-- The state where the length at the place is read. -/
def lengthView (st : State σ) (p : ActPath) : State σ :=
  match p.base with
  | .root r => st.readMeasured (st.unused "the base read") r p.path "len"
  | .through ref => st.readMeasuredThrough (st.unused "the base read") ref p.path "len"

/-- What a view binds its value to, where the value has the type `ty`. -/
def viewed (view : State σ) (name : String) (ty : σ.Ty) : State σ × Term × σ.Ty :=
  ((view.bindOperand "the base" "the base's version" name).1,
    (view.bindOperand "the base" "the base's version" name).2, ty)

theorem bindPlace_view (st : State σ) (p : ActPath) :
    st.bindPlace p = ((baseView st p).tyOf ((baseView st p).canon (st.unused "the base read"))).map
      (viewed (baseView st p) (st.unused "the base read")) := rfl

theorem bindMeasured_view (st : State σ) (p : ActPath) :
    st.bindMeasured p "len" = ((lengthView st p).tyOf ((lengthView st p).canon (st.unused "the base read"))).map
      (viewed (lengthView st p) (st.unused "the base read")) := rfl

theorem worded_base : Worded "the base" :=
  ⟨'t', ['h', 'e', ' ', 'b', 'a', 's', 'e'], by decide, by decide⟩

theorem worded_base_read : Worded "the base read" :=
  ⟨'t', ['h', 'e', ' ', 'b', 'a', 's', 'e', ' ', 'r', 'e', 'a', 'd'], by decide, by decide⟩

namespace FactsDiffer

/-- As `Differ`, where nothing is said of the facts. -/
theorem differ (h : FactsDiffer s t) : Differ (fun _ => True) s t := ⟨h, fun _ off => absurd trivial off⟩

theorem base_read (h : FactsDiffer s t) : t.unused "the base read" = s.unused "the base read" :=
  h.unused worded_base_read []

theorem baseView (h : FactsDiffer s t) (p : ActPath) : FactsDiffer (baseView s p) (baseView t p) := by
  obtain ⟨base, path⟩ := p
  cases base with
  | root r =>
    show FactsDiffer (s.readPlace _ r path) (t.readPlace _ r path)
    rw [h.base_read]
    exact (h.differ.readPlace _ _ _).facts
  | through ref =>
    show FactsDiffer (s.readThrough _ ref path) (t.readThrough _ ref path)
    rw [h.base_read]
    exact (h.differ.readThrough _ _ _).facts

theorem lengthView (h : FactsDiffer s t) (p : ActPath) : FactsDiffer (lengthView s p) (lengthView t p) := by
  obtain ⟨base, path⟩ := p
  cases base with
  | root r =>
    show FactsDiffer (s.readMeasured _ r path "len") (t.readMeasured _ r path "len")
    rw [h.base_read]
    exact (h.differ.readMeasured _ _ _ _).facts
  | through ref =>
    show FactsDiffer (s.readMeasuredThrough _ ref path "len") (t.readMeasuredThrough _ ref path "len")
    rw [h.base_read]
    exact (h.differ.readMeasuredThrough _ _ _ _).facts

/-- An operand is bound to the same term in both. -/
theorem bindOperand_term (h : FactsDiffer s t) {root : String} (word : Worded root) (ver x : String) :
    (t.bindOperand root ver x).2 = (s.bindOperand root ver x).2 := by
  have roots : t.nodeRoots = s.nodeRoots := by
    obtain ⟨⟨_, rfl⟩, _⟩ := h
    rfl
  unfold State.bindOperand
  rw [h.termOf]
  cases s.termOf x with
  | name y =>
    show Term.name _ = Term.name _
    rw [h.names, roots, h.unused word]
  | _ => rfl

theorem startsInRun (h : FactsDiffer s t) (base : PathBase) : t.startsInRun base = s.startsInRun base := by
  unfold State.startsInRun
  rw [h.projectionOf, h.targetsOf, h.nodes]

end FactsDiffer

/-- The value at a place is bound in the one exactly where it is in the other. -/
theorem bindPlace_alike (h : FactsDiffer s t) (p : ActPath) : (t.bindPlace p).isSome = (s.bindPlace p).isSome := by
  rw [bindPlace_view, bindPlace_view, Option.isSome_map, Option.isSome_map, h.base_read, (h.baseView p).canon,
    (h.baseView p).tyOf]

/-- What is asked of the value a length is read of depends on its term and its type. -/
private theorem measured_alike (h : FactsDiffer s t) (p : ActPath) {α : Type} {K : State σ × Term × σ.Ty → Option α}
    (same : ∀ a b x ty, (K (a, x, ty)).isSome = (K (b, x, ty)).isSome) :
    ((t.bindMeasured p "len").bind K).isSome = ((s.bindMeasured p "len").bind K).isSome := by
  have view := h.lengthView p
  rw [bindMeasured_view, bindMeasured_view, h.base_read, view.canon, view.tyOf]
  cases (lengthView s p).tyOf ((lengthView s p).canon (s.unused "the base read")) with
  | none => rfl
  | some ty =>
    show (K (viewed (lengthView t p) _ ty)).isSome = (K (viewed (lengthView s p) _ ty)).isSome
    unfold viewed
    rw [view.bindOperand_term worded_base]
    exact same _ _ _ _

/-- A place has a length in the one exactly where it has one in the other. -/
theorem lengthAt_alike (h : FactsDiffer s t) (p : ActPath) : (t.lengthAt p).isSome = (s.lengthAt p).isSome := by
  obtain ⟨base, path⟩ := p
  have whole : ((t.bindMeasured ⟨base, path⟩ "len").bind fun (view, x, ty) =>
        match fixedLen σ ty x with
        | some n => some (view, n)
        | none => if σ.hasMeasure ty "len" then some (view, .measure x "len") else none).isSome =
      ((s.bindMeasured ⟨base, path⟩ "len").bind fun (view, x, ty) =>
        match fixedLen σ ty x with
        | some n => some (view, n)
        | none => if σ.hasMeasure ty "len" then some (view, .measure x "len") else none).isSome := by
    refine measured_alike h ⟨base, path⟩ fun a b x ty => ?_
    dsimp only
    cases fixedLen σ ty x with
    | some n => rfl
    | none => cases σ.hasMeasure ty "len" <;> rfl
  cases base with
  | root r =>
    unfold State.lengthAt
    dsimp only
    rw [h.projectionOf, h.targetsOf, h.nodes]
    cases s.projectionOf r with
    | none => cases path <;> exact whole
    | some ref =>
      cases path with
      | cons _ _ => exact whole
      | nil =>
        dsimp only
        cases (s.targetsOf s.nodes.length ref).isEmpty with
        | true => rfl
        | false =>
          -- `rfl` alone would first compare the two states the run's length is read in.
          cases (s.targetsOf s.nodes.length ref).all (·.capture.isRun) with
          | true => exact (rfl : true = true)
          | false =>
            cases (s.targetsOf s.nodes.length ref).all (!·.capture.isRun) with
            | true => exact whole
            | false => rfl
  | through ref =>
    unfold State.lengthAt
    dsimp only
    rw [h.targetsOf, h.nodes]
    cases path with
    | cons _ _ => exact whole
    | nil =>
      dsimp only
      cases (s.targetsOf s.nodes.length ref).isEmpty with
      | true => rfl
      | false =>
        cases (s.targetsOf s.nodes.length ref).all (·.capture.isRun) with
        | true => exact (rfl : true = true)
        | false =>
          cases (s.targetsOf s.nodes.length ref).all (!·.capture.isRun) with
          | true => exact whole
          | false => rfl

end StateProof
end Kernel
