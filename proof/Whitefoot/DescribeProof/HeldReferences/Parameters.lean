import Whitefoot.DescribeProof.Forms.Narrowing
import Whitefoot.DescribeProof.HeldReferences.TypedOpen

/-!
# Reference parameters along a transfer

The entry nodes remain in the state. Leaving a scope or opening an
object can remove a record of a formal, but cannot add one. At a join
we follow one input retained by the join, even if all are contradictory.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend RootsMade

variable {σ : StateSetting} {S T : State σ}

/-- An entry witnessing the origin of all remaining formal records. -/
def HasEntry (S : State σ) : Prop :=
  S.WellFormed = true ∧ ∃ sig : EntrySig σ, sig.formed = true ∧
    (∀ n ∈ (entryRoots σ sig).nodes, n ∈ S.nodes) ∧
    (∀ e ∈ S.known, e ∈ (entryRoots σ sig).known)

/-- A retained formal names a reference parameter even when the
arrival at which its entry version was created is no longer available. -/
theorem HasEntry.parameter (h : HasEntry S) {r : String} {d : FormalReads}
    (formal : S.formal? r = some d) :
    ∃ t, S.tyOf (entryVerName d.parameter) = some t ∧ (σ.referent t).isSome = true := by
  obtain ⟨wf, sig, hf, nodes, known⟩ := h
  obtain ⟨x, t, hp, rfl, rfl⟩ := entry_observed_of_mem hf (known _ (Growing.known_of_formal formal))
  have refers : (σ.referent t).isSome = true := ((params_apart hf).2.2 _ hp).2
  obtain ⟨_, ref⟩ := Option.isSome_iff_exists.1 refers
  have param : (⟨entryVerName x, .ver (.value ("&" ++ x)), t⟩ : SNode σ) ∈ S.nodes :=
    nodes _ (entryRoots_node_of hf hp (by simp [paramNodes, ref]))
  exact ⟨t, tyOf_of_mem (wellFormed_iff.1 wf).nodup param, refers⟩

theorem HasEntry.move (h : HasEntry S) (wf : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (records : ∀ e ∈ T.known, e ∈ S.known) : HasEntry T := by
  obtain ⟨_, sig, hf, nodes, known⟩ := h
  exact ⟨wf, sig, hf, fun n hn => sub n (nodes n hn), fun e he => known e (records e he)⟩

theorem HasEntry.along (h : HasEntry S) (wf : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (same : T.known = S.known) : HasEntry T :=
  h.move wf sub (by rw [same]; exact fun _ h => h)

theorem HasEntry.acts (laws : StateLaws σ) (h : HasEntry S) {acts : List (Act σ)}
    (ok : S.actsFormed acts = true) : HasEntry (S.applyAll acts) := by
  induction acts generalizing S with
  | nil => exact h
  | cons act acts ih =>
    simp only [State.actsFormed, Bool.and_eq_true] at ok
    obtain ⟨sub, wf⟩ := Identities.perform_ok laws h.1 ok.1
    refine ih (h.move wf sub ?_) ok.2
    intro e he
    by_cases keeps : keepsRoots act = true
    · rwa [(act_from laws h.1 ok.1 keeps).known] at he
    cases act with
    | declare =>
      obtain ⟨_, _, _, _, _, _, same, _⟩ := declare_state ok.1
      rwa [same] at he
    | atomic root ver ty site =>
      rw [(atomic_from S root ver ty site).1] at he
      exact (List.mem_filter.1 he).1
    | leave root =>
      exact (List.mem_filter.1 (show e ∈ S.known.filter (·.1 != root) from he)).1
    | _ => exact absurd rfl keeps

theorem HasEntry.call (laws : StateLaws σ) (h : HasEntry S) {info : CallInfo σ}
    (ok : info.formedIn S = true) : HasEntry (callContinuation σ S info) := by
  obtain ⟨_, _, _, _, callWF, _⟩ := transfersExtend σ (fun _ _ => false) laws
  have called := callWF S info h.1 ok
  exact h.along called.2 called.1.1.1 (call_from laws h.1 ok).known

theorem HasEntry.params (laws : StateLaws σ) (h : HasEntry S) {a : ArrivalAt σ} {v : SValuation}
    (cover : CoversUnder σ S a v) : FormalTypes S := by
  obtain ⟨wf, _, hf, nodes, known⟩ := h
  exact formal_types_of_entry laws hf wf cover nodes known

variable {R : Reader} {src : SourceProgram}

theorem point_entry (know : FormalsApart.RunsKnown R src) :
    ∀ p S, R.stateAt src p = some S → HasEntry S := by
  have laws := know.laws
  obtain ⟨_, _, _, headerWF, _, invariantWF, joinWF⟩ := transfersExtend _ (R.derives src) laws
  refine Formed.states_induction know.formed (fun _ S => HasEntry S) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p S h
    have more := readMeasures_more laws (wellFormed_iff.1 h.1)
    exact h.along more.wf.wellFormed more.quiet.adds.nodes more.quiet.known
  · intro p _ sig _ hf
    have start := entry_before_measures laws hf
    exact ⟨start.2.wellFormed, sig, hf, start.1.adds.nodes, by rw [start.1.known]; exact fun _ h => h⟩
  · intro p _ q acts S _ _ h ok
    exact h.acts laws ok
  · intro p _ j f ins fork sts _ _ _ joined each
    have all : ∀ S ∈ sts, HasEntry S := by
      intro S hs
      obtain ⟨_, _, _, _, h, ok, rfl⟩ := each S hs
      exact h.acts laws ok
    have parts := JoinStages.joinFormed_parts joined
    obtain ⟨wf, extend⟩ := joinWF j fork sts joined (fun s hs => (all s hs).1)
    have pick : ∃ s ∈ sts, basisContradictory (R.setting src) s = false ∨
        sts.all (basisContradictory (R.setting src) ·) = true := by
      by_cases possible : ∃ s ∈ sts, basisContradictory (R.setting src) s = false
      · obtain ⟨s, hs, ok⟩ := possible
        exact ⟨s, hs, .inl ok⟩
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ parts.nonempty
      refine ⟨s, hs, .inr (List.all_eq_true.2 fun t ht => ?_)⟩
      cases no : basisContradictory (R.setting src) t with
      | true => rfl
      | false => exact False.elim (possible ⟨t, ht, no⟩)
    obtain ⟨s, hs, kept⟩ := pick
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
    exact (all s hs).along wf (extend i s hi kept).1 ((JoinStages.join_whole_grows j fork sts).known.trans
      ((Formed.join_known parts).trans (parts.known s hs).symm))
  · intro p _ q acts hd nexts S into _ h ok formed
    have before := h.acts laws ok
    have entered := headerWF _ hd nexts before.1 formed
    exact before.along entered.2.2.2.2.2 entered.2.2.2.2.1.1.1
      (header_from laws (R.derives src) before.1 formed (HeaderCounters.header_own know.reads into)).known
  · intro p _ q pre info post S _ _ h ok call after
    exact ((h.acts laws ok).call laws call).acts laws after
  · intro p _ q acts inv site S _ _ h ok
    have before := h.acts laws ok
    have stated := invariantWF _ inv site before.1
    exact before.along stated.2 stated.1.1.1 (invariant_from laws (R.derives src) before.1 inv site).known

theorem transfer_entry (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) :
    HasEntry (S.applyAll pre) := by
  obtain ⟨formed, start⟩ := transfers_start R src accepts know.reads p S _ mem
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  refine HasEntry.acts know.laws ?_ formed.1
  rcases start with ⟨state, _⟩ | ⟨T, before, info, state, ok, call, rfl, _⟩
  · exact point_entry know p S state
  · exact ((point_entry know p T state).acts know.laws ok).call know.laws call

/-- Only the two kinds of writes still need a proof about the new store. -/
theorem typed_steps (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (writes : ∀ p S pre act post, (p, some S, pre ++ act :: post) ∈ (R.symbolic src).transfers (R.derives src) →
      WriteStep (S.applyAll pre) act) : TypesStep R src := by
  intro p S pre act post mem
  have h := transfer_entry know accepts (pre := pre) mem
  exact typed_step know.laws (fun cover => h.params know.laws cover) act (writes p S pre act post mem)

end Kernel.DescribeProof.HeldReferences
