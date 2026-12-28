import Whitefoot.DescribeProof.KnownReferents.Proved
import Whitefoot.DescribeProof.Operations

/-!
# The range obligation of a source transfer [REF-4]

The machine also has acts for pages and segments. The source walk
forms an interval with endpoints. This distinction matters because
the judgment of an all-segments selector asks no endpoint question.
-/

namespace Kernel.DescribeProof.SavedPlaces

open KnownReferents

variable {σ : StateSetting} {R : Reader} {src : SourceProgram}

/-- Extract the act list independently of the state at which it starts.
The list after a call starts in the continuation state. -/
theorem transfer_walks (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    (mem : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src)) :
    ∃ F, KnownReferents.Walks F acts := by
  obtain ⟨f, hf, part⟩ := RootTypes.transfers_parts R src mem
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  obtain ⟨table, nexts, starts⟩ := part_walks R src (source_walks R src accepts reads laws f hf) entry
  refine ⟨sourceFixes (R.stateParams src) f, ?_⟩
  have same : ∀ {x : SPt × Option (State (R.setting src)) × List (Act (R.setting src))},
      (p, some st, acts) = x → KnownReferents.Walks (sourceFixes (R.stateParams src) f) x.2.2 →
        KnownReferents.Walks (sourceFixes (R.stateParams src) f) acts := by
    intro x eq h
    subst x
    exact h
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := table t ht
    obtain ⟨q, into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ => exact same (List.mem_singleton.1 hx) I.2
    | header q as h => exact same (List.mem_singleton.1 hx) I.1.2
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact same e.symm (I y hy).2
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · exact same e I.2.1
      · exact same (List.mem_singleton.1 hx) I.2.2
  · exact same e (nexts n hn y hy).2
  · exact same e (starts s hs).2

theorem interval_of_walk {F : KnownReferents.Fixes} {acts : List (Act σ)} (walk : KnownReferents.Walks F acts)
    {name len root : String} {path : SPath} {ty : σ.Ty} {sel : Capture} {e : Term}
    (mem : .formRange name len root path ty sel e ∈ acts) :
    ∃ mode lo hi parent, sel = .interval mode lo hi parent := by
  induction walk with
  | nil => cases mem
  | calm c _ ih =>
    rcases List.mem_cons.1 mem with rfl | tail
    · exact c.2
    · exact ih tail
  | pair c pair _ ih =>
    rcases List.mem_cons.1 mem with rfl | tail
    · exact c.2
    rcases List.mem_cons.1 tail with head | tail
    · obtain ⟨_, _, _, _, rfl, _⟩ := pair
      cases head
    · exact ih tail

theorem interval_judged (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {name len root : String} {path : SPath} {ty : (R.setting src).Ty} {sel : Capture} {e : Term}
    (mem : (p, some st, pre ++ .formRange name len root path ty sel e :: post) ∈
      (R.symbolic src).transfers (R.derives src)) :
    ∃ mode lo hi parent, sel = .interval mode lo hi parent ∧
      judgeRange (R.derives src) (st.applyAll pre) root path (.interval mode lo hi parent) = [] := by
  obtain ⟨_, walk⟩ := transfer_walks accepts reads laws mem
  obtain ⟨mode, lo, hi, parent, eq⟩ := interval_of_walk walk (List.mem_append.2 (.inr List.mem_cons_self))
  subst sel
  have judged := accepts.states
  unfold stateRejections at judged
  simp only [List.append_eq_nil_iff] at judged
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, ranges⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := judged
  exact ⟨mode, lo, hi, parent, rfl, act_judged ranges mem rfl⟩

end Kernel.DescribeProof.SavedPlaces
