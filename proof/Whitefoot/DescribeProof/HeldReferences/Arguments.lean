module

public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.HeldReferences.Returns

/-!
# Sources of call arguments

The operand facts from #2162 distinguish reading an ordinary binding
from forming a new reference. A subsequent move may clear the list of
temporaries without ending the reference.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing
open _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes

variable {σ : StateSetting}

/-- The acts of an evaluation leave every root its place. -/
private theorem operands_place : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
    ArgumentActs acts → st.actsFormed acts = true → ActsTaken σ st acts a b prior out → (∃ v, out v) →
      b.place = a.place
  | [], _, _, _, _, _, _, _, taken, _ => by
    cases taken
    rfl
  | act :: acts, st, a, b, prior, out, evals, formed, taken, some_ => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', _, first, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨v, _, _, covers, _, took⟩ := PassedLive.one_covered first (PassedLive.taken_from later some_)
    exact (operands_place (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest later some_).trans
      (PassedLive.operand_act_place (evals act List.mem_cons_self) one took (show v.place = a.place from covers.2.1))

theorem read_argument (laws : StateLaws σ) {st : State σ} (w : WF st) {before since : List (Act σ)} {name r : String}
    {b c a : ArrivalAt σ} {there after out : SValuation → Prop} {v : SValuation} {h : Held} {q : Place}
    (formed : st.actsFormed (before ++ .read name r [] :: since) = true)
    (read : ActsTaken σ (st.applyAll before) [.read name r []] b c there after)
    (rest : ActsTaken σ ((st.applyAll before).perform (.read name r [])) since c a after out) (holds : out v)
    (covers : CoversUnder σ (st.applyAll (before ++ .read name r [] :: since)) a v)
    (plain : (st.applyAll before).formal? r = none) (evals : ArgumentActs since)
    (content : contentIn (evalAll σ v (st.applyAll (before ++ .read name r [] :: since)))
      ((st.applyAll (before ++ .read name r [] :: since)).canon name) = some h)
    (refers : h.targets.isSome = true) (at_ : b.place r = some q) (spare : PassedLive.Spared h b since)
    (own : ∀ root ver p, Act.write root [] .consumed ver ∈ since → b.place root = some p → p.root ≠ q.root) :
    ArgumentSource st (before ++ .read name r [] :: since) a v name h :=
  Or.inl (PassedLive.held_at_end laws w formed read rest holds covers plain evals content refers at_ spare fun _ => own)

theorem formed_argument (laws : StateLaws σ) {st : State σ} (w : WF st)
    {before since : List (Act σ)} {act : Act σ} {name : String} {h : Held}
    {c a : ArrivalAt σ} {after out : SValuation → Prop} {v : SValuation}
    (formed : st.actsFormed (before ++ act :: since) = true)
    (rest : ActsTaken σ ((st.applyAll before).perform act) since c a after out)
    (holds : out v) (evals : ArgumentActs since) (spare : PassedLive.Spared h c since)
    (is : (∃ root path ty, act = .form name root path ty none) ∨
      (∃ len root path ty sel e, act = .formRange name len root path ty sel e) ∨
      (∃ ref path ty, act = .refPart name ref path ty) ∨
      (∃ len ref mode lo hi ty e, act = .slice name len ref mode lo hi ty e) ∨
      ∃ len map set ty e, act = .entries name len map set ty e) :
    ArgumentSource st (before ++ act :: since) a v name h := by
  obtain ⟨first, tail⟩ := formed_append formed
  obtain ⟨one, later⟩ := formed_cons tail
  obtain ⟨gives, old, new⟩ := PassedLive.form_names one is
  have places := operands_place evals later rest ⟨v, holds⟩
  have ws := RootTypes.perform_wf laws (applyAll_wf laws w first) one
  have stay := (PassedLive.operands_keep laws ws later evals).2.2.1
  have has : (st.applyAll (before ++ act :: since)).has name = true := by
    obtain ⟨n, mem, called⟩ := has_iff.1 new
    rw [RootTypes.applyAll_append, ← called]
    exact has_of_mem (stay n mem)
  have canon := (applyAll_wf laws w formed).canon has
  refine Or.inr (Or.inr ⟨before, act, since, rfl, gives, ?_, ?_, ?_, ?_⟩)
  · rw [canon]; exact old
  · rw [canon]; exact new
  · intro z hz
    rcases PassedLive.argument_act_cases (evals z hz) with moved | quiet
    · exact .inr moved
    · exact .inl quiet.1
  · intro root ver p mem at_
    exact spare root ver p mem (by rw [← places]; exact at_)

end Kernel.DescribeProof.HeldReferences
