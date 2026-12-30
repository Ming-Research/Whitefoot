import Whitefoot.DescribeProof.Expressions.ExchangeConsumed
import Whitefoot.DescribeProof.Expressions.AfterTaken
import Whitefoot.DescribeProof.PassedLive
import Whitefoot.DescribeProof.RootsOnce

/-!
# The binding of the first exchange operand [OP-11, REF-2]

Use the history of the operand acts, including each consumption, to
recover the original holder. A surviving target alone does not suffice.
-/

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {act : ActId} {prior out : SValuation → Prop} {bs : List (Act σ)}

/-- A whole binding holding an integer cannot also hold a reference. -/
theorem exchange_index_not_holder {s : Store} {p q : Place} {z : Int} {g : Held}
    (index : s.root? p.root = some (.owned (.int 64 false z)))
    (stored : s.get? q = some g) (refers : g.targets.isSome = true) : p.root ≠ q.root := by
  intro eq
  rw [eq] at index
  cases q with
  | mk r path =>
    change s.root? r = _ at index
    cases path with
    | nil =>
      have same : s.root? r = some g := stored
      rw [index] at same
      cases same
      cases refers
    | cons i rest => simp [Store.get?, index, Owned.at?] at stored

/-- The target and its backing selectors are spared for different
reasons. The former still has a root at the read. The latter are
either outside this activation or backed by sets in its store. -/
theorem exchange_binding_after (laws : StateLaws σ)
    {rd : ActReads σ} {name : String} {fuel : Nat} {operand : Tree} {right : PlaceAt}
    (made : placeActs rd name fuel operand = some (bs, right))
    (once : RootsMade.OneEach S) (formed : S.actsFormed bs = true)
    (taken : ActsTaken σ S bs a b prior out) (given : out w)
    (after : AfterTaken act S (S.applyAll bs) a.store b.store v w)
    {ref : String} {g : Held} {tr ty : σ.Ty} {q : Place} {idx : String → Option Int} {path : SPath}
    (held : S.holdersOf ref ≠ []) (valid : heldReferenceValid S a v ref = true)
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr)
    (selected : selectedPlace σ a.store idx ty g path = some q)
    (slots : ∀ base es ks, g = .range base es ks → ExchangeSlots base.toPlace es)
    (moves : ∀ root ver p, Act.write root [] .consumed ver ∈ bs → a.place root = some p →
      q.root ≠ p.root ∧ (∃ z, a.store.root? p.root = some (.owned (.int 64 false z))) ∧
      ∀ x ∈ g.selectors, x.root ≠ p.root ∨ selectorBacked (a.store.get? x) = true) :
    heldReferenceValid (S.applyAll bs) b w ref = true ∧ (S.applyAll bs).holdersOf ref ≠ [] := by
  obtain ⟨⟨r, ver⟩, holder, p, hp, live, same⟩ := heldReferenceValid_source valid held
  have stored := (sameHeld_eq same).trans content
  have refers : g.targets.isSome = true := by
    obtain ⟨_, shape, _⟩ := selected_below selected
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have carry := after.carried
  have root := once.listed_ver (List.mem_filter.1 holder).1
  have spare : PassedLive.Spared g a bs := by
    intro x k y mem at_
    obtain ⟨away, ⟨_, integer⟩, keys⟩ := moves x k y mem at_
    exact exchange_consume_spares selected slots away fun z hz =>
      (keys z hz).elim id (exchange_index_misses integer)
  have evals : Formed.ArgumentActs bs := (Formed.argument_walks rd fuel).place _ _ _ made
  obtain ⟨place, got, still, version⟩ := PassedLive.holder_kept laws (r := r)
    (wellFormed_iff.1 carry.before) formed evals taken ⟨w, given⟩ (by rw [root]; rfl)
    hp stored refers live spare (fun x k y mem at_ => by
      obtain ⟨_, integer⟩ := (moves x k y mem at_).2.1
      exact exchange_index_not_holder integer stored refers)
  have known := known_of_content content
  have has_ := has_of_tyOf typed
  have kept : (r, ver) ∈ (S.applyAll bs).holdersOf ref := by
    refine List.mem_filter.2 ⟨mem_of_lookup _ (version.trans root), ?_⟩
    dsimp only
    rw [carry.names ref known, carry.node has_, carry.node (carry.version root)]
    exact (List.mem_filter.1 holder).2
  refine ⟨PassedLive.holder_valid kept (by rw [place]; exact hp) still got ?_, ?_⟩
  · rw [carry.names ref known, carry.content has_, content]
  · intro empty
    rw [empty] at kept
    cases kept

end Kernel.DescribeProof
