module

public import Whitefoot.DescribeProof.Expressions.ExchangeTransfer
public import Whitefoot.DescribeProof.Expressions.ExchangeUnbound
public import Whitefoot.DescribeProof.Expressions.FoundReads
public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.DescribeProof.HeldReferences.Access
public import Whitefoot.DescribeProof.HeldReferences.Known
public import Whitefoot.ExchangeOrigin
public import Whitefoot.StateProof.ExitView

/-!
# What the first write of an exchange saves for the second [OP-11]

The first write may end the reference the second one goes through. The arrival after it can
save the version of every binding whose reference it spares (`marked_run`). Where a binding
holds that reference, the second write finds its target by the binding's version
(`saved_target_of_holder`). A reference no binding holds is a temporary, which nothing ends,
but the binding it was taken from may have ended.
-/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof
open HeldReferences (Spares)

variable {σ : StateSetting}

/-- A change that leaves a value and ends nothing a reference selects spares it. -/
theorem spared_of_spares {p : Place} {y h : Held} (spares : Spares p (some y) (some h)) :
    h.spared p false = true := by
  unfold Held.spared
  rw [Bool.and_eq_true]
  constructor
  · cases h with
    | range b es ks =>
      change (!p.covers b.toPlace) = true
      rw [spares.run b es ks rfl]
      rfl
    | _ => rfl
  · refine List.all_eq_true.2 fun x mem => ?_
    cases over : p.covers x with
    | false => rfl
    | true =>
      rw [spares.held h rfl x mem over]
      simp

/-- A binding that holds a reference value has the value's content. -/
theorem holder_content {st : State σ} (wf : st.WellFormed = true)
    (plain : ∀ r ver n old y, (r, ver) ∈ st.roots → st.node? ver = some n →
      n.kind ≠ .ver (.write old [] (.value y))) {v : SValuation} {ref r ver : String}
    (mem : (r, ver) ∈ st.holdersOf ref) {g : Held}
    (content : contentIn (evalAll σ v st) (st.canon ref) = some g) :
    contentIn (evalAll σ v st) ver = some g := by
  obtain ⟨root, kinds⟩ := HeldReferences.holder_kind mem
  rcases kinds with ⟨n, node, kind⟩ | ⟨n, node, kind | ⟨old, kind⟩⟩
  · obtain ⟨among, named⟩ := node?_mem node
    rw [← named] at content
    have value := val_content wf among kind content
    unfold nodeContent at value
    rw [kind] at value
    exact value
  · obtain ⟨among, named⟩ := node?_mem node
    have value := node_content wf v among
    unfold evalNode nodeContent at value
    rw [kind] at value
    rw [← named]
    exact value.trans content
  · exact absurd kind (plain r ver n old _ root node)

/-- The version the arrival saved still has the targets and the content of the reference the
second write goes through. -/
theorem saved_target_of_holder (laws : StateLaws σ) {S T : State σ} {v w : SValuation} {b : ArrivalAt σ}
    (carry : Carried S T v w) (canon : T.canon = S.canon)
    (plain : ∀ r ver n old y, (r, ver) ∈ S.roots → S.node? ver = some n →
      n.kind ≠ .ver (.write old [] (.value y))) {ref r ver : String} (mem : (r, ver) ∈ S.holdersOf ref)
    {g : Held} {tr ty : σ.Ty} {xs : List String} (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (typed : S.tyOf (S.canon ref) = some tr) (refers : σ.referent tr = some ty)
    (keeps : ∀ x, (S.rootVer x).isSome = true → (T.rootVer x).isSome = true)
    (mark : b.saved = some (xs, S.roots.map (·.1))) (among : ver ∈ xs) (there : ReferentThere σ b.store ty g) :
    SavedTarget T b w ref := by
  have has_ := has_of_tyOf typed
  obtain ⟨_, targets, known, types⟩ := HeldReferences.holder_link_of_plain laws carry.before plain mem
  have hasV : S.has ver = true := has_of_tyOf (types.symm.trans typed)
  have self := canon_of_has carry.before has_
  have selfV := canon_of_has carry.before hasV
  refine ⟨⟨_, _, ver, mark, among, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x listed
    obtain ⟨⟨y, k⟩, at_, rfl⟩ := List.mem_map.1 listed
    exact keeps y (ExitProof.lookup_isSome_of_mem (k := y) (b := k) at_)
  · rw [canon, targets_carried carry (ref := S.canon ref) (.inl has_) (by rw [self]; exact has_),
      targets_carried carry (ref := ver) (.inl hasV) (by rw [selfV]; exact hasV)]
    exact targets
  · rw [canon, HeldReferences.known_in carry.before carry.after carry.adds.nodes has_,
      HeldReferences.known_in carry.before carry.after carry.adds.nodes hasV]
    exact known
  · rw [canon, carry.type has_, carry.type hasV]
    exact types
  · rw [canon, carry.content has_, carry.content hasV, content]
    exact (holder_content carry.before plain mem content).symm
  · intro h rty value type
    rw [canon, carry.content has_, content] at value
    rw [canon, carry.type has_, typed] at type
    cases value
    obtain rfl : ty = rty := Option.some.inj (refers.symm.trans type)
    exact there

/-- The first write saves the version of a binding whose reference is valid before it and
which it spares. -/
theorem mem_sparedVersions {st : State σ} {a : ArrivalAt σ} {r ver : String} {p q : Place} {g : Held}
    (root : (r, ver) ∈ st.roots) (formal : st.formal? r = none) (at_ : a.place r = some q)
    (still : σ.refValid a.history q.root = true) (stored : a.store.get? q = some g)
    (spared : g.spared p false = true) : ver ∈ sparedVersions st a p := by
  refine List.mem_map.2 ⟨(r, ver), List.mem_filter.2 ⟨root, ?_⟩, rfl⟩
  simp [sparedBinding, formal, at_, still, stored, spared]

/-- What the first write saves is what it may. -/
theorem markKept_marked {st : State σ} {a b : ArrivalAt σ} {p : Place} {h : Option Held} (here : h.isNone = false) :
    markKept st a (markedAt st a p b) p h = true := by
  unfold markKept markedAt
  refine Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, List.all_eq_true.2 fun x mem => ?_⟩
  obtain ⟨⟨r, ver⟩, listed, rfl⟩ := List.mem_map.1 mem
  obtain ⟨root, spared⟩ := List.mem_filter.1 listed
  refine List.any_eq_true.2 ⟨(r, ver), root, Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, ?_⟩⟩
  rw [here]
  exact spared

/-- The first write may save the version of every binding whose reference is valid before
it and which it spares. -/
theorem marked_run {st : State σ} {l : PlaceAt} {right fst : String} {act : Act σ} {a b : ArrivalAt σ}
    {held out : SValuation → Prop} (writes : l.writing right fst = some act)
    (taken : ActsTaken σ st [act] a b held out) (ordinary : ExchangeOrigin.Ordinary st a held act)
    {p : Place} {y : Held}
    (written : ∀ v, held v → CoversUnder σ st a v → WrittenAt st v a p (some y) act) :
    ∃ out', ActsTaken σ st [act] a (markedAt st a p b) held out' := by
  refine ⟨_, taken_one (fun v hv cover => ?_) (.ordinary ordinary)⟩
  obtain ⟨batch, fresh, step⟩ := prepare_one taken v hv cover
  refine ⟨batch, fresh, ?_⟩
  have target := written v hv cover
  have memo := evalAll_supply v st batch fresh
  have saves : ∀ h : Option Held, WriteGives st (evalAll σ (v.supply batch) st) h (.value right) →
      markKept st a (markedAt st a p b) p h = true := by
    intro h gives
    cases h with
    | none => exact nomatch (gives.2 : false = true)
    | some _ => exact markKept_marked rfl
  cases through : l.through with
  | some ref =>
    simp only [PlaceAt.writing, through, Option.some.injEq] at writes
    subst act
    obtain ⟨t, p', h', listed, sel, only, valid, address, gives, put, same, attributed, apart, typed, history,
      resolves, leaves, _⟩ := step
    obtain ⟨⟨t', only', address'⟩, _⟩ := target
    have only_ := only
    rw [memo] at only_
    obtain rfl : t = t' := (List.cons.inj (only_.symm.trans only')).1
    have address_ := address
    rw [throughPlace_supply fresh] at address_
    obtain rfl : p' = p := Option.some.inj (address_.symm.trans address')
    exact ⟨t, p', h', listed, sel, only, valid, address, gives, put, same, attributed, apart, typed, history,
      resolves, leaves, saves h' gives, nofun⟩
  | none =>
    simp only [PlaceAt.writing, through] at writes
    obtain ⟨root', _, rfl⟩ := Option.map_eq_some_iff.1 writes
    obtain ⟨p', h', stands, address, gives, put, same, attributed, apart, typed, history, alike, leaves, _⟩ := step
    have address_ := address
    rw [placeUnder_supply fresh] at address_
    obtain rfl : p' = p := Option.some.inj (address_.symm.trans target.1)
    exact ⟨p', h', stands, address, gives, put, same, attributed, apart, typed, history, alike, leaves,
      saves h' gives, nofun⟩

end Kernel.DescribeProof
