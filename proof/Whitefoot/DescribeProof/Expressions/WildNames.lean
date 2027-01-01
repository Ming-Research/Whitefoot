module

public import Whitefoot.DescribeProof.Expressions.AtomForms
public import Whitefoot.DescribeProof.Expressions.RunNames
public import Whitefoot.DescribeProof.RootTypes.Referents

/-!
# The offsets of the places a reading knows (part L8, #2200)

A reading gives the place a reference binding refers to by the borrows it was made from
(`referentWithin`). A subscript there stands for any offset, so it has the name `*`
(`listed_wild`). A run is not formed below such a place, and the names of the paths that
its acts use are those its own acts gave (`names_made`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open RootTypes

/-- Each subscript of the path stands for any offset. -/
def Wild (path : SPath) : Prop := ∀ i, SStep.index i ∈ path → i = "*"

theorem Wild.nil : Wild [] := fun _ mem => by cases mem

theorem Wild.append {xs ys : SPath} (one : Wild xs) (two : Wild ys) : Wild (xs ++ ys) := fun i mem =>
  (List.mem_append.1 mem).elim (one i) (two i)

theorem Wild.names {path : SPath} (h : Wild path) : ∀ n ∈ SPath.subscripts path, n = "*" := by
  intro n mem
  unfold SPath.subscripts at mem
  obtain ⟨step, listed, is⟩ := List.mem_filterMap.1 mem
  cases step with
  | index i =>
    have is : some i = some n := is
    cases is
    exact h _ listed
  | field => cases is
  | payload => cases is

theorem wild_index {s : Tree} {i : String} (h : wildStep s = some (.index i)) : i = "*" := by
  unfold wildStep at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h
    · cases h
      rfl
    · cases h
  · cases h

theorem wild_mapped : ∀ {ss : List Tree} {path : SPath}, ss.mapM wildStep = some path → Wild path
  | [], path, h => by
    have h : some [] = some path := h
    cases h
    exact .nil
  | s :: ss, path, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, one, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, rest, h⟩ := Option.bind_eq_some_iff.1 h
    have h : some (x :: xs) = some path := h
    cases h
    intro i mem
    rcases List.mem_cons.1 mem with is | mem
    · rw [← is] at one
      exact wild_index one
    · exact wild_mapped rest i mem

theorem wild_path {steps : List Tree} {path : SPath} (h : wildPath steps = some path) : Wild path :=
  wild_mapped h

theorem within_wild {f : SourceFn} {positions : List SPos} : ∀ (n : Nat) (at_ : SPos) (r : String) (rp : ReferentPlace),
    referentWithin f positions n at_ r = some rp → Wild rp.path := by
  intro n
  induction n with
  | zero =>
    intro at_ r rp h
    unfold referentWithin at h
    cases h
  | succ n ih =>
    intro at_ r rp h
    unfold referentWithin at h
    obtain ⟨_, h⟩ := guarded h
    split at h
    · cases h
      exact .nil
    · obtain ⟨⟨formed, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      have last : Wild payload := by
        obtain ⟨_, _, _, from_⟩ := source_of source
        rcases from_ with ⟨_, none_⟩ | ⟨_, _, _, v, field, _, _, _, _, _, _, _, is⟩
        · rw [none_]
          exact .nil
        · rw [is]
          intro i mem
          cases List.mem_singleton.1 mem
      split at h
      · next y steps hk =>
        obtain ⟨b, _, h⟩ := Option.bind_eq_some_iff.1 h
        cases steps with
        | nil =>
          obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
          cases start
          obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          exact (Wild.nil.append (wild_path wild)).append last
        | cons s rest =>
          dsimp only at h
          split at h
          · obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨above, inner, e⟩ := Option.map_eq_some_iff.1 start
            cases e
            obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            exact ((ih _ _ _ inner).append (wild_path wild)).append last
          · obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            cases start
            obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            exact (Wild.nil.append (wild_path wild)).append last
      · cases h

/-- No walk of a statement reads a place with an offset of its own for what a binding
refers to. -/
theorem listed_wild {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {fn : SourceFn}
    {pt : SourcePt} {tree : Tree} {rd : ActReads σ} {fuel : Nat} {q : SPos} {written : Tree → Tree}
    (listed : (tree, rd, fuel, q, written) ∈ rowReads prm sp source fn pt) : WildPlaces rd := by
  have own : ∀ {q r rp}, selectedReferent (prm.storage source) fn q r = some rp →
      ∀ n ∈ SPath.subscripts rp.path, n = "*" := by
      intro q r rp h
      obtain ⟨old, hit, _, sub⟩ := selectedReferent_source h
      exact Wild.names (path := rp.path) (fun i mem => within_wild _ _ _ _ hit i (sub mem))
  unfold rowReads at listed
  split at listed
  · cases listed
  · dsimp only at listed
    rcases List.mem_cons.1 listed with is | listed
    · cases is
      exact fun _ _ => own
    · rcases List.mem_append.1 listed with listed | listed
      · obtain ⟨mv, _, is⟩ := List.mem_map.1 listed
        cases is
        exact fun _ _ => own
      · split at listed
        · cases List.mem_singleton.1 listed
          intro r rp h
          unfold guardedReads at h
          dsimp only at h
          split at h
          · unfold guardReadsAt at h
            dsimp only at h
            split at h
            · cases h
              exact Wild.nil.names
            · exact own h
          · exact own h
        · cases listed

end DescribeProof
end Kernel
