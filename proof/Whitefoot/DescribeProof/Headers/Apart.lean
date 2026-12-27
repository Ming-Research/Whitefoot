import Whitefoot.DescribeProof.ClauseReads.RootsLive

/-!
# The bindings a loop's relations read are no constants (part L8, #2020)

Formation asks it of the header's values and of the state before an invariant
statement (`Into.formedIn`), and an accepted program's code is formed.
-/

namespace Kernel
namespace DescribeProof.Headers

open RootsLive _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env}

/-- What formation says of the transfer into a point whose rule is not the
default. -/
theorem point_formed {w : Witness R} {permits : HostPermits} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received) {q : SPt}
    {i : Into (R.setting src) SPt} (into : SymCode.into (R.symbolic src) q = i) (other : i ≠ .step q []) :
    ∃ nexts, nexts = (SymCode.nextInputs (R.symbolic src) q).filterMap
        (fun (x : SPt × List (Act (R.setting src))) =>
          (stateAt (R.symbolic src) (R.derives src) x.1).map (·.applyAll x.2)) ∧
      Into.formedIn (R.derives src) (stateAt (R.symbolic src) (R.derives src)) nexts i = true := by
  have formed := (acceptedCodeFormed R src h.accepts h.reads).2 q
    (listed_order h.accepts h.reads (into_listed h.reads into other))
  unfold SymCode.formedAt at formed
  dsimp only at formed
  rw [into, Bool.and_eq_true] at formed
  exact ⟨_, rfl, formed.2⟩

theorem invariant_apart {w : Witness R} {permits : HostPermits} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received) {q p : SPt}
    {acts : List (Act (R.setting src))} {inv : LocalInvariant} {site : String} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site) (state : R.stateAt src p = some st) :
    (st.applyAll acts).bindingsApart (Stated.rel inv.rel).names = true := by
  obtain ⟨_, _, here⟩ := point_formed h into fun eq => by cases eq
  have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
  simp only [Into.formedIn, state', Option.map_some, Option.getD_some, Bool.and_eq_true] at here
  exact here.1.2

/-- What formation says of a header beside `header_formed`: the bindings its
relations read are no constants in its values, and its summaries describe each
of its inputs. -/
theorem header_judged {w : Witness R} {permits : HostPermits} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received) {q e : SPt}
    {eacts : List (Act (R.setting src))} {i : HeaderInfo} {est : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .header e eacts i) (stateE : R.stateAt src e = some est) :
    (headerValues (R.setting src) (R.derives src) (est.applyAll eacts) i).bindingsApart
        (i.stated.flatMap Stated.names).eraseDups = true ∧
      i.describesInput (est.applyAll eacts) = true ∧
      ∀ p acts st, (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q → R.stateAt src p = some st →
        i.describesInput (st.applyAll acts) = true := by
  obtain ⟨nexts, is, here⟩ := point_formed h into fun eq => by cases eq
  have state' : stateAt (R.symbolic src) (R.derives src) e = some est := stateE
  simp only [Into.formedIn, state', Option.map_some, Option.getD_some, Bool.and_eq_true] at here
  obtain ⟨⟨⟨_, _⟩, apart⟩, ⟨_, _, _, describes⟩, _⟩ := here
  have each := List.all_eq_true.1 describes
  refine ⟨apart, each _ List.mem_cons_self, fun p acts st next state => each _ (List.mem_cons_of_mem _ ?_)⟩
  rw [is]
  refine List.mem_filterMap.2 ⟨(p, acts), next, ?_⟩
  show (stateAt (R.symbolic src) (R.derives src) p).map _ = _
  rw [show stateAt (R.symbolic src) (R.derives src) p = some st from state]
  rfl

end DescribeProof.Headers
end Kernel
