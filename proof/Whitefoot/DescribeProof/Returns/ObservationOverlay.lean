module

public import Whitefoot.DescribeProof.ReferentVersions.Replacements

/-!
# A loop overlay along one observation

The incoming version agrees with the capture at the cut and in shape
on the way there. Neither side has to reach the cut. If a child is
absent, comparison stops at that child.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {N R : PlaceSet} {old incoming input final : Owned} {q : Path}

/-- Compare one subtree and the shapes of its ancestors. -/
def ReadAlong (a b : Option Owned) (q : Path) : Prop :=
  (a.bind (·.at? q)) = b.bind (·.at? q) ∧
    ∀ p : Path, p <+: q → shapeAt a p = shapeAt b p

theorem ReadAlong.same (a : Option Owned) (q : Path) : ReadAlong a a q :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem cons_read {x y : Owned} {i : Nat} :
    ReadAlong (some x) (some y) (i :: q) ↔
      x.shape = y.shape ∧ ReadAlong (x.at? [i]) (y.at? [i]) q := by
  have step (a : Owned) (p : Path) :
      a.at? (i :: p) = (a.at? [i]).bind (·.at? p) := rel_at?_append a [i] p
  constructor
  · rintro ⟨value, shapes⟩
    have root := shapes [] List.nil_prefix
    rw [shapeAt_nil, shapeAt_nil] at root
    refine ⟨Option.some.inj root, ?_, ?_⟩
    · rw [← step, ← step]
      exact value
    · intro p pre
      have sub := shapes (i :: p) (List.cons_prefix_cons.mpr ⟨rfl, pre⟩)
      rw [shapeAt_some, shapeAt_some, step, step y] at sub
      exact sub
  · rintro ⟨root, value, shapes⟩
    constructor
    · change x.at? (i :: q) = y.at? (i :: q)
      rw [step, step y, value]
    · rintro (_ | ⟨j, p⟩) pre
      · rw [shapeAt_nil, shapeAt_nil]
        exact congrArg some root
      obtain ⟨rfl, le⟩ := List.cons_prefix_cons.mp pre
      rw [shapeAt_some, shapeAt_some, step, step y]
      exact shapes p le

private theorem mix_shape {x y : Owned} (h : SameParts x y) (heap : x.heap? = y.heap?) :
    x.shape = y.shape := by
  cases h with
  | agg hp hp' _ _ _ eq =>
    have same : hp = hp' := Option.some.inj heap
    simp [Owned.shape, same, eq]
  | keyed => rfl

theorem ReadAlong.mixed (same : ReadAlong (some old) (some input) q) (mix : Mix old input final) :
    ReadAlong (some final) (some input) q := by
  have value : old.at? q = input.at? q := same.1
  refine ⟨(mix.at_same value).trans value, ?_⟩
  intro p pre
  have shape := same.2 p pre
  rw [shapeAt_some, shapeAt_some] at shape ⊢
  rcases mix.at p with eq | eq | ⟨a, b, c, ha, hb, hc, localMix⟩
  · rwa [eq]
  · rw [eq]
  rw [ha, hb] at shape
  rw [hc, hb]
  cases localMix with
  | left => exact shape
  | right => rfl
  | parts _ _ _ header heap _ _ _ =>
    have project (w : Owned) : w.heap? = w.shape.map Prod.fst := by cases w <;> rfl
    have alike : a.heap? = b.heap? := by
      rw [project, project, show a.shape = b.shape from Option.some.inj shape]
    have stored : c.heap? = b.heap? := heap.elim (·.trans alike) id
    rcases header with left | right
    · exact (congrArg some (mix_shape left (alike.trans stored.symm)).symm).trans shape
    · exact congrArg some (mix_shape right stored.symm).symm

/-- Descend through just the named child of each common aggregate.
The room condition is needed when the incoming version has grown. -/
theorem ReadAlong.overlay (change : DiffersAt N R old incoming)
    (laid : DiffersAt N R old final) (takes : TakesAt N final input)
    (room : Roomy R final input) (mix : Mix old input final)
    (same : ReadAlong (some incoming) (some input) q) :
    ReadAlong (some final) (some input) q := by
  induction change generalizing input final q with
  | named here =>
    have eq : final = input := by simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
    rw [eq]
    exact .same _ _
  | same => exact same.mixed mix
  | @parts N R hp t os ys growth one kids ih =>
    cases q with
    | nil =>
      have eq : Owned.agg hp t ys = input := by
        have value := same.1
        simpa [Owned.at?] using value
      subst input
      rw [mix.settled (.parts growth one kids) laid takes room]
      exact .same _ _
    | cons i tail =>
      rcases laid.from_agg with here | ⟨rs, rfl, _, other, sub⟩
      · have eq : final = input := by simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
        rw [eq]
        exact .same _ _
      obtain ⟨header, child⟩ := cons_read.mp same
      have agg : ∃ xs, input = .agg hp t xs ∧ ys.length = xs.length := by
        cases input with
        | agg h' t' xs =>
          obtain ⟨rfl, pair⟩ := Prod.mk.inj (Option.some.inj header)
          obtain ⟨rfl, len⟩ := Prod.mk.inj pair
          exact ⟨xs, rfl, len⟩
        | _ => cases header
      obtain ⟨xs, rfl, width⟩ := agg
      have even : rs.length = xs.length := by
        rcases mix.header with ⟨_, eq⟩ | ⟨_, eq⟩
        · simp only [Owned.partCount] at eq
          rcases growth with sameSize | ⟨grows, le⟩
          · omega
          · have := room [] hp hp t rs xs grows (.nil _) (by simp [Owned.at?]) (by simp [Owned.at?])
            omega
        · exact eq.symm
      apply cons_read.mpr
      refine ⟨by simp [Owned.shape, even], ?_⟩
      rw [at_part, at_part] at child ⊢
      by_cases named : N [(some t, i)]
      · have eq : (rs.get? i).join = (xs.get? i).join := by
          by_cases lt : i < rs.length
          · have get := takes [i] (by rw [tagsTo_agg]; exact named) (.one lt) (.one _ _)
            rwa [at_part, at_part] at get
          have absent : ∀ ps : Parts, ps.length ≤ i → ps.get? i = none := by
            intro ps le
            cases h : ps.get? i with
            | none => rfl
            | some v => exact absurd (get?_lt ps i v h) (Nat.not_lt_of_ge le)
          rw [absent rs (by omega), absent xs (by omega)]
        rw [eq]
        exact .same _ _
      cases ho : (os.get? i).join with
      | none =>
        rw [(other i named).1 ho, ← (one i named).1 ho]
        exact child
      | some o =>
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
          (show (ys.get? i).join ≠ none from fun h => by rw [(one i named).2 h] at ho; cases ho)
        obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
          (show (rs.get? i).join ≠ none from fun h => by rw [(other i named).2 h] at ho; cases ho)
        have presence := child.2 [] List.nil_prefix
        rw [shapeAt_nil, shapeAt_nil, hy] at presence
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
          (show (xs.get? i).join ≠ none from fun h => by rw [h] at presence; cases presence)
        rw [hy, hx] at child
        rw [hz, hx]
        have atInput : (Owned.agg hp t xs).at? [i] = some x := by rwa [at_part]
        refine ih i o y ho hy (sub i o z ho hz) (takes.child hz atInput) (room.child hz atInput) ?_ child
        have step := mix.step i
        rw [at_part, at_part, at_part, ho, hx, hz] at step
        rcases step with eq | eq | ⟨_, _, _, a, b, c, m⟩
        · cases eq
          exact .left _ _
        · cases eq
          exact .right _ _
        · cases a
          cases b
          cases c
          exact m

end Kernel.ReferentVersions
