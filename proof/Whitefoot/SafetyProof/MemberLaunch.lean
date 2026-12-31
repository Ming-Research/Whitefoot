module

public import Whitefoot.SafetyProof.MemberEntry
public import Whitefoot.CallProof.MemberTrace
public import Whitefoot.CallProof.MemberStart
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.ConcurrencyProof.MemberRestrict

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

variable {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
  {m b : Machine P} {p j : Nat} {s y : StrandId} {k : MemberKey}

/-- A fresh listing fixes the index even when several histories reach the same machine. -/
theorem atCut (run : RunTo c env ms p) (lt : j < p)
    (step : stepBy c env (ms j) s = some (ms (j + 1)))
    (fresh : (y, k) ∉ (ms j).members) (listed : (y, k) ∈ (ms (j + 1)).members)
    (taken : k.taken = true) :
    ∃ st g es cs q, MemberLaunch c env ms p j st g es cs q y k ∧ st.id = s := by
  obtain ⟨i, st, g, es, cs, q, L⟩ := member_launched (run.before (show j + 1 ≤ p from lt)) listed taken
  have bound := L.begins.lt
  have eq : i = j := by
    apply Classical.byContradiction
    intro ne
    have earlier : i + 1 ≤ j := by omega
    exact fresh (members_of_reaches (run.started (show i + 1 ≤ p by omega))
      (run.reaches earlier (Nat.le_of_lt lt)) L.begins.listed)
  subst i
  refine ⟨st, g, es, cs, q, L.within lt, ?_⟩
  obtain ⟨_, _, _, ready⟩ := L.running
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have parent := left.parentAt (List.mem_of_find?_eq_some ready.lookup) rfl
  have changed : (ms (j+1)).strand? st.id ≠ (ms j).strand? st.id := by
    rw [parent, ready.lookup]
    intro same
    have modes := (congrArg Strand.mode (Option.some.inj same)).trans ready.mode
    cases modes
  apply Classical.byContradiction
  intro ne
  have inv := FrameStep.inv_reaches (run.started (Nat.le_of_lt lt)) (FrameStep.inv_start c)
  have rel := FrameStep.stepAt_rel (src := .strand s) inv step
  have bad := ready.lookup.symm.trans (rel.strands st.id ne changed).1
  cases bad

/-- No old event or launch event can be charged to the newly allocated origin. -/
theorem birthHistory (birth : MemberStart c env m y k b) :
    ∀ (i : Nat) (e : Event) (a : Access), b.trace[i]? = some e → y <+: e.origin → e.kind = .access a → False := by
  obtain ⟨u, s, reach, step, rest, fresh, listed, tk⟩ := birth
  obtain ⟨path, n, t, run, _, lt, rfl, rfl⟩ := path_through (src := .strand s) reach step rest
  obtain ⟨st, g, es, cs, q, L, _⟩ := atCut run lt step fresh listed tk
  obtain ⟨look, idle, mode, frames, store, evs, row⟩ := L.site
  let site : MemberSite P := ⟨path t, st, g, es, cs, q, store, path (t+1)⟩
  have occ : site.Occurs c env m :=
    ⟨reach, look, mode, idle, frames, ⟨evs, row⟩, L.choice, L.begins.begins.step, rest⟩
  have starts : site.Starts y k := by
    refine ⟨L.origin, ?_, tk, L.index, ?_, fresh, listed⟩
    · rw [L.origin]; exact L.count
    · rw [L.origin]; exact L.id
  intro i e a found below kind
  exact LaunchAccesses.noAccessAtLaunch occ starts found kind below

end Kernel.MemberEntry
