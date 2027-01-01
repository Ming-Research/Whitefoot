module

public import Whitefoot.DescribeProof.Expressions.ExchangeSlots
public import Whitefoot.StateProof.Fits
public import Whitefoot.StateProof.Header.SummaryInputs

/-!
# The selectors and physical slots of a saved exchange operand

A header choice copies a particular incoming value, including its
selectors. A local selection adds a selector of its own [PRE-1].
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}

/-- Invert the actual choice. The entering edge and a backedge both
use the incoming version, even when the location has a cover. -/
theorem exchange_choice_input {input : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (formed : h.formedIn st nexts = true) (wf : (headerSummaries st h).WellFormed = true)
    {r : String} {ls : List HeaderLoc} {l : HeaderLoc}
    (hr : (r, ls) ∈ h.summaries) (hl : l ∈ ls) {w : SValuation}
    (from_ : SummaryFrom σ st input h v w a) {g : Held}
    (choice : contentIn (evalAll σ w (headerSummaries st h)) (h.choiceName r l.root l.numbered) = some g) :
    ∃ p t ver, a.place r = some p ∧ σ.refValid a.history p.root = true ∧
      incomingTargets input v r = [t] ∧ t.root = l.root ∧ input.rootVer r = some ver ∧
      contentIn (evalAll σ v input) ver = some g := by
  have ok := HeaderSummary.headerFormed_of formed
  obtain ⟨ty, ht⟩ := (ok.typed r ls hr).1
  have key : h.choiceName r l.root l.numbered ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  have node := (HeaderSummary.summariesShape ok).choices r ls hr _ key ty ht
  rw [HeaderArrived.own_content wf w node, from_.2 r ls hr _ key,
    HeaderArrived.withSummaries_choice ok.apart hr hl] at choice
  by_cases live : ((a.place r).any fun p => σ.refValid a.history p.root) = true
  · rw [ite_eq_left live] at choice
    obtain ⟨p, hp, valid⟩ := (Option.any_eq_true _ _).1 live
    split at choice
    · rename_i one
      have roots := beq_iff_eq.1 one
      obtain ⟨ver, hver, content⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 choice).1
      cases targets : incomingTargets input v r with
      | nil => rw [targets] at roots; cases roots
      | cons t ts =>
        rw [targets, List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at roots
        exact ⟨p, t, ver, hp, valid, by rw [roots.2], (Prod.mk.inj roots.1).1, hver, content⟩
    · cases choice
  · rw [ite_eq_right live] at choice
    cases choice

/-- The sparse slot is indexed by the key bytes. The ordinal in the
selection only tells which key to use. -/
theorem exchange_entries_origin {name map set : String} {ty : σ.Ty} {extent : Term}
    (selected : mapEntriesAt σ st v a name map set ty extent = true)
    {b : RunBase} {es ks : List Place} (value : v.own name = some (.range b es ks)) :
    ExchangeSlots b.toPlace es ∧
    ∃ ms q ss keys, contentIn (evalAll σ v st) (st.canon map) = some (.ref b.toPlace ms) ∧
      contentIn (evalAll σ v st) (st.canon set) = some (.ref q ss) ∧
      (ownedAt a.store q).bind Prelude.KeySet.ofOwned = some keys ∧
      selectorBacked (a.store.get? q) = true ∧
      b.keyed = true ∧ es = keys.keys.map b.toPlace.entry ∧ ks = ms ++ ss ++ [q] := by
  obtain ⟨_, p, ms, q, ss, keys, _, hm, hs, got, _, _, _, own, _⟩ := mapEntriesAt_parts selected
  cases Option.some.inj (value.symm.trans own)
  refine ⟨⟨[Layout.slots], ?_⟩, ms, q, ss, keys, hm, hs, got, ?_, rfl, rfl, rfl⟩
  · intro e mem
    obtain ⟨key, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨Sparse.index key, rfl⟩
  · obtain ⟨x, at_, read⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨ps, rfl, _⟩ := Prelude.KeySet.ofOwned_parts read
    unfold ownedAt at at_
    cases found : a.store.get? q with
    | none => rw [found] at at_; cases at_
    | some g =>
      rw [found] at at_
      cases g with
      | owned val => cases at_; rfl
      | ref | range => cases at_

/-- Taking a whole integer binding for a subscript cannot consume
a key set backed by that store, even below a field of the root. -/
theorem exchange_index_misses {s : Store} {r : Root} {bits : Nat} {signed : Bool} {z : Int}
    (integer : s.root? r = some (.owned (.int bits signed z))) {q : Place}
    (key : selectorBacked (s.get? q) = true) : q.root ≠ r := by
  rintro rfl
  cases q with
  | mk root path =>
    cases path <;> simp [Store.get?, integer, Owned.at?, selectorBacked] at key

end Kernel.DescribeProof
