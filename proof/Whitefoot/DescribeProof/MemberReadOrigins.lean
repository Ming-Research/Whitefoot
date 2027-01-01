module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.MemberPreparation

/-!
# Origins of places selected by a source reading

An arrival record can select a binding from the activation's entry or
from an earlier opening. Keep the machine that supplied the place, without
requiring the machines in the list to execute against one another.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open ReadyArrivalsProof

namespace ReadOrigins

abbrev History := List (Machine SourcePt)

def Captured (ms : History) (act : ActId) (p : Place) : Prop :=
  ∃ t ∈ ms, ∃ x, referredPlace t.store act x = some p

def Records (ms : History) (w : ArrivalState SourcePt) : Prop :=
  ∀ s act r, w.get (s, act) = some r →
    (∃ t ∈ ms, t.store = r.entry) ∧ ∀ e ∈ r.opened, Captured ms act e.2

variable {ms : History} {m : Machine SourcePt} {joinOf : JoinMap SourcePt}
  {preds : SourcePt → List SourcePt} {opens : SourcePt → List (String × String)}

private theorem opened (mem : m ∈ ms) (act : ActId) :
    ∀ (pairs : List (String × String)) (os : List (String × Place)),
      (∀ e ∈ os, Captured ms act e.2) →
        ∀ e ∈ openedAfter m.store act pairs os, Captured ms act e.2
  | [], _, h => h
  | (r, x) :: rest, os, h => by
    refine opened mem act rest
      ((referredPlace m.store act x).toList.map (r, ·) ++ os.filter (·.1 != r)) fun e he => ?_
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact ⟨m, mem, x, Option.mem_toList.mp hq⟩
    · exact h e (List.mem_filter.mp he).1

private theorem step {w : ArrivalState SourcePt} (mem : m ∈ ms) (h : Records ms w)
    (a : StepArrival SourcePt) : Records ms (arrivalStep joinOf preds opens w a m) := by
  intro s act r hr
  by_cases same : (s, act) = (a.strand, a.frame.readAct)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [step_get_self] at hr
    cases found : w.get (a.strand, a.frame.readAct) with
    | none =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      exact ⟨⟨m, mem, rfl⟩, fun e (h : e ∈ ([] : List (String × Place))) => by cases h⟩
    | some r0 =>
      rw [found] at hr
      obtain rfl := Option.some.inj hr
      have old := h _ _ _ found
      exact ⟨old.1, opened mem _ _ _ old.2⟩
  · rw [step_get_other w a m same] at hr
    exact h s act r hr

private theorem into (mem : m ∈ ms) :
    ∀ (as : List (StepArrival SourcePt)) (w : ArrivalState SourcePt), Records ms w →
      Records ms (arrivalsInto joinOf preds opens w as m)
  | [], _, h => h
  | a :: as, w, h => into mem as (arrivalStep joinOf preds opens w a m) (step mem h a)

private theorem records : ∀ (prior : History) (t : Machine SourcePt), t :: prior ⊆ ms →
    ∀ w, recordsAt joinOf preds opens (t :: prior) = some w → Records ms w
  | [], t, sub, w, h => by
    rw [recordsAt_one] at h
    cases h
    exact into (sub List.mem_cons_self) _ _ fun _ _ _ h => by simp [ArrivalState.get] at h
  | m0 :: before, t, sub, w, h => by
    obtain ⟨u, hu⟩ := recordsAt_some (joinOf := joinOf) (preds := preds) (opens := opens) before m0
    rw [recordsAt_cons hu] at h
    cases h
    exact into (sub List.mem_cons_self) _ _
      (records before m0 (fun _ hn => sub (List.mem_cons_of_mem _ hn)) u hu)

private theorem places {entry : Store} (old : ∃ t ∈ ms, t.store = entry)
    {os : List (String × Place)} {act : ActId} (h : ∀ e ∈ os, Captured ms act e.2)
    {r : String} {p : Place} (at_ : placesAt entry os act referentBinding r = some p) :
    p = rootPlace act r ∨ Captured ms act p := by
  unfold placesAt at at_
  split at at_
  · split at at_
    · exact .inl (Option.some.inj at_).symm
    · next plain =>
      split at at_
      · rename_i found
        cases at_
        exact .inr (h _ (Opening.mem_of_lookup found))
      · split at at_
        · exact .inl (by rw [rootPlace_binding _ plain]; exact (Option.some.inj at_).symm)
        · obtain ⟨t, ht, rfl⟩ := old
          exact .inr ⟨t, ht, _, at_⟩
  · next own => exact .inl (by rw [rootPlace_binding _ (constantOfRoot_own own)]; exact (Option.some.inj at_).symm)

theorem placeAt {R : Reader} {src : SourceProgram} {prior : History} {s : StrandId}
    {f : Frame SourcePt} {n : String} {p : Place}
    (at_ : (R.reading src m prior s f).place n = some p) :
    p = rootPlace f.readAct n ∨ Captured (m :: prior) f.readAct p := by
  obtain ⟨w, hw⟩ := recordsAt_some (joinOf := (R.symbolic src).joinOf) (preds := (R.symbolic src).preds)
    (opens := (R.symbolic src).opens) prior m
  have hw' : R.recordsOf src (m :: prior) = some w := hw
  unfold Reader.reading arrivalRead recordKey at at_
  dsimp only at at_
  rw [hw', Option.bind_some] at at_
  cases found : w.get (s, f.readAct) with
  | none =>
    simp only [found, Option.map_none, Option.getD_none] at at_
    exact places ⟨m, List.mem_cons_self, rfl⟩ (fun _ h => by cases h) at_
  | some rec_ =>
    simp only [found, Option.map_some, Option.getD_some] at at_
    have old := records prior m (List.Subset.refl _) w hw _ _ _ found
    exact places old.1 old.2 at_

theorem selected {R : Reader} {src : SourceProgram} {prior : History} {s : StrandId}
    {f : Frame SourcePt} {r : Root} (read : R.ReadsRoot src m prior s f r) :
    (∃ n, r = .binding f.readAct n) ∨ (∃ c, r = .constant c) ∨ ∃ p, Captured (m :: prior) f.readAct p ∧ p.root = r := by
  obtain ⟨_, _, x, _, p, at_, rfl⟩ := read
  rcases placeAt at_ with rfl | cap
  · unfold rootPlace
    split
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inl ⟨_, rfl⟩
  · exact .inr (.inr ⟨_, cap, rfl⟩)

#print axioms selected

end ReadOrigins
end Kernel.DescribeProof.MemberStacks
