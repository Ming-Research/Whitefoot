import Fixtures.MemberCopies
import Whitefoot.CallProof.WriteTransport

/-! # Ordered edges and covering writes of the member schedules [PAR-1] -/

namespace MemberProbe.CopyCases

open Kernel Kernel.CallProof

/-- The index counts transitions, with the initial machine at zero. -/
def machines (start : Machine SourcePt) : List Turn → Nat → Machine SourcePt
  | [], _ => start
  | _ :: _, 0 => start
  | edge :: rest, i + 1 => machines edge.post rest i

theorem recordedEdge {steps : List Turn} {pick : Nat → Nat → Nat}
    {c : Started SiteCode} {remaining : Nat} {start : Machine SourcePt}
    (record : traceOf c pick remaining start = some steps) (i : Nat) (lt : i < steps.length) :
    ∃ z, stepBy c taking.unordered (machines start steps i) z =
      some (machines start steps (i+1)) := by
  induction remaining generalizing start steps i with
  | zero => simp [traceOf] at record
  | succ n ih =>
    cases chosen : (strandSteps c taking.unordered start)[pick n (strandSteps c taking.unordered start).length]? with
    | none =>
      simp [traceOf, chosen] at record
      subst steps
      simp at lt
    | some pair =>
      obtain ⟨z, u⟩ := pair
      cases tail : traceOf c pick n u with
      | none => simp [traceOf, chosen, tail] at record
      | some rest =>
        simp [traceOf, chosen, tail] at record
        subst steps
        cases i with
        | zero =>
          have member := List.mem_of_getElem? chosen
          unfold strandSteps at member
          obtain ⟨st, _, lookup⟩ := List.mem_filterMap.mp member
          obtain ⟨v, step, eq⟩ := Option.map_eq_some_iff.mp lookup
          have same : v = u := congrArg Prod.snd eq
          subst v
          exact ⟨st.id, by cases rest <;> exact step⟩
        | succ i => exact ih tail i (Nat.lt_of_succ_lt_succ lt)

theorem recordedRun {steps : List Turn} {pick : Nat → Nat → Nat}
    {c : Started SiteCode} {remaining : Nat}
    (record : traceOf c pick remaining (Machine.start c) = some steps) :
    RunTo c taking.unordered (machines (Machine.start c) steps) steps.length := by
  refine ⟨by cases steps <;> rfl, ?_⟩
  intro i lt
  obtain ⟨z, step⟩ := recordedEdge record i lt
  exact ⟨.strand z, step⟩

private def bindingRoot : Root → Bool
  | .binding _ _ => true
  | _ => false

/-- This fixture accepts only non-consuming writes or consumptions of
bindings as earlier covers. Object cleanup needs the general proof. -/
def checkWriters (ms : Nat → Machine SourcePt) (j t n : Nat) (y : StrandId) (a : Access) : Bool :=
  (List.range (t + 1)).all fun i =>
    if j < i then
      let events := stepAccesses (ms i) (ms (i+1))
      (if i = t then events.take n else events).all fun (z, e) =>
        if e.writes && e.place.covers a.place then
          y.isPrefixOf z && (decide (e.kind ≠ .consume) || bindingRoot e.place.root)
        else true
    else true

theorem checkWriters_sound {ms : Nat → Machine SourcePt} {j t n : Nat} {y : StrandId} {a : Access}
    (checked : checkWriters ms j t n y a = true) : CoverWriters ms j t n y a := by
  intro i h z x e after prior made write cover
  have le : i ≤ t := by unfold Precedes at prior; omega
  have ok := List.all_eq_true.mp checked i (List.mem_range.mpr (Nat.lt_succ_of_le le))
  rw [if_pos after] at ok
  let events := stepAccesses (ms i) (ms (i+1))
  have mem : (z, e) ∈ (if i = t then events.take n else events) := by
    split
    · apply List.mem_of_getElem? (i := h)
      rw [List.getElem?_take_of_lt (by unfold Precedes at prior; omega)]
      exact made.listed
    · exact List.mem_of_getElem? made.listed
  have pass := List.all_eq_true.mp ok (z, e) mem
  simp only [write, cover, Bool.and_self, if_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.isPrefixOf_iff_prefix] at pass
  refine ⟨?_, pass.1⟩
  rintro ⟨consume, ⟨kind, id, whole, _⟩, _⟩
  rcases pass.2 with other | binding
  · exact other consume
  · rw [whole] at binding
    cases kind <;> contradiction

#print axioms recordedRun
#print axioms checkWriters_sound

example {steps : List Turn} {pick : Nat → Nat → Nat}
    {c : Started SiteCode} (record : traceOf c pick fuel (Machine.start c) = some steps) :
    RunTo c taking.unordered (machines (Machine.start c) steps) steps.length :=
  recordedRun record

example {ms : Nat → Machine SourcePt} {j t n : Nat} {y : StrandId} {a : Access}
    (checked : checkWriters ms j t n y a = true) : CoverWriters ms j t n y a :=
  checkWriters_sound checked

end MemberProbe.CopyCases
