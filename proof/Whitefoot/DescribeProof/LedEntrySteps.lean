import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.LedEntries
import Whitefoot.DescribeProof.EntryWay
import Whitefoot.DescribeProof.VersionsKept
import Whitefoot.DescribeProof.FormalsApart

/-!
# Keeping entry operands between points (#2191)

At the first point even an arbitrary valuation meets the input constraint.
Use the entry store and coverage there. Allow a different current store
with the same placement and entry store, so that waiting and empty steps
need no assumption about coverage of an earlier machine.
-/

namespace Kernel.LedAlike

open StateProof StateProof.Extend DescribeProof FormsProof

variable {σ : StateSetting} {st T : State σ} {a b : ArrivalAt σ}
  {prior out : SValuation → Prop} {params : List String}

def EntryAt (st : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) (params : List String) : Prop :=
  ∀ b : ArrivalAt σ, b.entry = a.entry → b.place = a.place →
    ∀ v, prior v → CoversUnder σ st b v → EntryValues st v params

theorem EntryAt.here (h : EntryAt st a prior params) :
    ∀ v, prior v → CoversUnder σ st a v → EntryValues st v params :=
  h a rfl rfl

theorem EntryAt.others (h : EntryAt st a prior params) (entry : b.entry = a.entry)
    (place : b.place = a.place) : EntryAt st b prior params :=
  fun c e p => h c (e.trans entry) (p.trans place)

theorem EntryAt.start (laws : StateLaws σ) {sig : EntrySig σ} (arrived : EntryArrival σ sig a) :
    EntryAt (stateAtEntry σ sig).readMeasures a (fun _ => True) (sig.params.map (·.1)) := by
  intro b entry place v _ covered
  obtain ⟨quiet, well⟩ := entry_state laws arrived.1
  apply EntryValues.initial arrived entry place covered well
  intro x mem
  rw [quiet.roots, quiet.formal?]
  obtain ⟨⟨y, t, ref⟩, param, rfl⟩ := List.mem_map.1 mem
  exact ⟨entryRoots_root_param arrived.1 param, formal?_of_name (entryRoots_names_param arrived.1 param)⟩

theorem EntryAt.measures (h : EntryAt st a prior params) (laws : StateLaws σ)
    (well : st.WellFormed = true) : EntryAt st.readMeasures a prior params := by
  intro b entry place v held covered
  have values := h b entry place v held (covers_down laws well covered)
  obtain ⟨after, sub, _⟩ := StateProof.measuresCover laws well
  exact values.kept well after sub.1.1 (Identities.keeps_refl st v)

theorem EntryAt.acts (h : EntryAt st a prior params) (laws : StateLaws σ)
    {acts : List (Act σ)} (taken : ActsTaken σ st acts a b prior out)
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true) :
    EntryAt (st.applyAll acts) b out params := by
  cases acts with
  | nil => cases taken; exact h
  | cons act acts =>
    obtain ⟨mid, inputs, first, rest⟩ := FormsProof.taken_split [act] (ys := acts) taken
    intro _ _ _ w held _
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, next⟩ := Identities.perform_ok laws well formed.1
    obtain ⟨u, from_, keeps⟩ := Identities.acts_keep laws rest next formed.2 w held
    obtain ⟨v, before, covered, kept⟩ := fromAct_keeps (from_one first u from_)
    obtain ⟨nodes, after⟩ := Identities.acts_ok laws acts _ next formed.2
    exact ((h.here v before covered).kept well next sub kept).kept next after nodes keeps
  | known st act acts a a' b inputs _ _ out _ _ rest =>
    intro _ _ _ w held _
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨sub, next⟩ := Identities.perform_ok laws well formed.1
    obtain ⟨u, from_, keeps⟩ := Identities.acts_keep laws rest next formed.2 w held
    obtain ⟨v, before, covered, kept⟩ := fromAct_keeps from_.1
    obtain ⟨nodes, after⟩ := Identities.acts_ok laws acts _ next formed.2
    exact ((h.here v before covered).kept well next sub kept).kept next after nodes keeps

theorem EntryAt.call (h : EntryAt st a prior params) (laws : StateLaws σ)
    {info : CallInfo σ} (well : st.WellFormed = true) (formed : info.formedIn st = true)
    (b : ArrivalAt σ) (result : Held) :
    EntryAt (callContinuation σ st info) b (FromCall st info a b result prior) params :=
  fun _ _ _ _ from_ _ => EntryValues.called laws well formed h.here from_

theorem EntryAt.invariant (h : EntryAt st a prior params) (laws : StateLaws σ)
    (well : st.WellFormed = true) (derives : State σ → Obligation → Bool) (inv : LocalInvariant) (site : String) :
    EntryAt (st.localInvariant derives inv site) a (FromInput st a prior) params := by
  rintro _ _ _ w ⟨v, held, cover, kept⟩ _
  obtain ⟨sub, after⟩ := (transfersExtend σ derives laws).2.2.2.2.2.1 st inv site well
  exact (h.here v held cover).kept well after sub.1.1 kept

theorem EntryAt.joined (h : EntryAt st a prior params) (laws : StateLaws σ)
    {j : String} {fork : State σ} {inputs : List (State σ)} {i : Nat}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ s ∈ inputs, s.WellFormed = true)
    (at_ : inputs[i]? = some st) (possible : basisContradictory σ st = false) (b : ArrivalAt σ) :
    EntryAt (join σ j fork inputs) b
      (fun w => ∃ v, prior v ∧ CoversUnder σ st a v ∧ w = v.atJoin st a j i) params := by
  rintro _ _ _ _ ⟨v, held, covers, rfl⟩ _
  have unnamed : st.namesJoin j = false := by
    have parts := formed
    simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨_, names⟩, _⟩, _⟩, _⟩, _⟩ := parts
    simpa using (names _ (List.mem_of_getElem? at_)).1
  obtain ⟨after, grows⟩ := (transfersExtend σ (fun _ _ => false) laws).2.2.2.2.2.2 j fork inputs formed wfs
  exact (h.here v held covers).kept (wfs _ (List.mem_of_getElem? at_)) after
    (grows i st at_ (.inl possible)).1 (Identities.keeps_atJoin unnamed v a i)

/-- At a back edge the old header's input, not the state of the
body, supplies the parameter versions from outside the loop. -/
theorem entry_next {input : State σ} {info : HeaderInfo} {last : SValuation → Prop}
    {prev : ArrivalAt σ} {derives : State σ → Obligation → Bool}
    (values : ∀ u, last u → EntryValues st u params)
    (same : ∀ v, prior v → CoversUnder σ input a v →
      ∃ u, last u ∧ CoversUnder σ (header σ derives st info) prev u ∧ KeepsInputs st u v) :
    ∀ w, FromHeader st input info a prior w → EntryValues st w params := by
  rintro w ⟨v, hv, cv, kept, _⟩ x mem
  obtain ⟨u, held, _, keeps⟩ := same v hv cv
  obtain ⟨h, t, value, ty, typed⟩ := values u held x mem
  obtain ⟨n, hn, eq⟩ := node_of_has (Iterations.has_of_content value)
  have equal := (keeps n hn).trans (kept n hn)
  rw [eq] at equal
  exact ⟨h, t, equal.symm.trans value, ty, typed⟩

end Kernel.LedAlike
