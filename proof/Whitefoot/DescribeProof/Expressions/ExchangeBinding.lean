module

public import Whitefoot.DescribeProof.Expressions.ExchangeConsumed
public import Whitefoot.DescribeProof.Expressions.AfterTaken
public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.RootsOnce
public import Whitefoot.DescribeProof.KnownReferents.Holds
public import Whitefoot.DescribeProof.OwnWriteHistory
public import Whitefoot.DescribeProof.FormalsApart

/-!
# Bindings of exchange operands [OP-11, REF-2]

Use the history of the operand acts, including each consumption, to
recover the original holder. A surviving target alone does not suffice.
-/

@[expose] public section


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
theorem exchange_spared_binding (laws : StateLaws σ)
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
    (spare : PassedLive.Spared g a bs)
    (moves : ∀ root ver p, Act.write root [] .consumed ver ∈ bs → a.place root = some p →
      q.root ≠ p.root ∧ (∃ z, a.store.root? p.root = some (.owned (.int 64 false z))) ∧
      ∀ x ∈ g.selectors, x.root ≠ p.root) :
    heldReferenceValid (S.applyAll bs) b w ref = true ∧ (S.applyAll bs).holdersOf ref ≠ [] := by
  obtain ⟨⟨r, ver⟩, holder, p, hp, live, same⟩ := heldReferenceValid_source valid held
  have stored := (sameHeld_eq same).trans content
  have refers : g.targets.isSome = true := by
    obtain ⟨_, shape, _⟩ := selected_below selected
    rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
  have carry := after.carried
  have root := once.listed_ver (List.mem_filter.1 holder).1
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

/-- The physical slots suffice to protect a run during a consumption. -/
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
      ∀ x ∈ g.selectors, x.root ≠ p.root) :
    heldReferenceValid (S.applyAll bs) b w ref = true ∧ (S.applyAll bs).holdersOf ref ≠ [] := by
  have spare : PassedLive.Spared g a bs := by
    intro x k y mem at_
    obtain ⟨away, _, keys⟩ := moves x k y mem at_
    exact exchange_consume_spares selected slots away keys
  exact exchange_spared_binding laws made once formed taken given after held valid content typed selected spare moves

/-- A direct write versions its named root. An indirect one versions
every candidate root, even those the valuation did not select. -/
theorem exchange_other_version {l : PlaceAt} {y fresh r : String} {op : Act σ}
    (made : l.writing y fresh = some op)
    (direct : l.through = none → l.root ≠ some r)
    (indirect : ∀ ref, l.through = some ref →
      ∀ t ∈ S.targetsOf S.nodes.length ref, r ≠ t.root) :
    (S.perform op).rootVer r = S.rootVer r := by
  unfold PlaceAt.writing at made
  cases via : l.through with
  | none =>
    rw [via] at made
    obtain ⟨root, found, rfl⟩ := Option.map_eq_some_iff.1 made
    have ne : r ≠ root := by rintro rfl; exact direct via found
    rw [State.perform]
    unfold State.write
    split
    · split
      · exact (setRoot_rootVer_ne _ _ ne).trans (addNode_rootVer _ _ _ _ _)
      · rfl
    · rfl
  | some ref =>
    rw [via] at made
    cases made
    rw [State.perform, writeThrough_eq]
    refine KnownReferents.fold_keeps (P := fun T : State σ => T.rootVer r = S.rootVer r)
      _ _ rfl fun T kept pair mem => ?_
    obtain ⟨t, i⟩ := pair
    have ne := indirect ref via t (KnownReferents.zipped_mem mem)
    unfold throughStep
    dsimp only
    split
    · split
      · exact (setRoot_rootVer_ne _ _ ne).trans ((addNode_rootVer _ _ _ _ _).trans
          ((addNode_rootVer _ _ _ _ _).trans kept))
      · exact kept
    · exact kept

/-- The binding holding the second reference cannot contain the owned
value read at the first place. The write preserves that binding even
when its selection subsequently becomes invalid. -/
theorem exchange_binding_stored {p q : Place} {s t : Store} {g y : Held} {x : Owned}
    (first : s.get? p = some (.owned x)) (stored : s.get? q = some g)
    (refers : g.targets.isNone = false) (put : s.put p (some y) = some t) :
    q ≠ p ∧ t.get? q = some g := by
  have root := (OwnWriteHistory.holds_whole stored refers).2
  have ne : p.root ≠ q.root := by
    intro eq
    cases p with
    | mk r path =>
      change r = q.root at eq
      rw [← eq] at root
      cases g with
      | owned => cases refers
      | ref | range => cases path <;> simp [Store.get?, root] at first
  exact ⟨fun eq => ne (congrArg Place.root eq.symm),
    (get?_put_apart put (FormalsApart.apart_of_root ne)).trans stored⟩

/-- Preserve the actual holder and its canonical content under the
valuation of the first write. Validity additionally needs its history. -/
theorem exchange_holder_version {T : State σ} {root old ref r ver : String}
    {ty tr : σ.Ty} {base p : Place} {path : Path} {g y : Held}
    (wf : S.WellFormed = true) (once : RootsMade.OneEach S)
    (write : Writes.Wrote S T a w root old ty base p path (some y))
    (memo : evalAll σ w S = evalAll σ v S)
    (holder : (r, ver) ∈ S.holdersOf ref)
    (typed : S.tyOf (S.canon ref) = some tr)
    (content : contentIn (evalAll σ v S) (S.canon ref) = some g)
    (kept : T.rootVer r = S.rootVer r) :
    (r, ver) ∈ T.holdersOf ref ∧ contentIn (evalAll σ w T) (T.canon ref) = some g := by
  have mem := (List.mem_filter.1 holder).1
  have present := has_of_tyOf typed
  have version := has_of_isVer (wf_rootVer wf _ mem)
  have nodes := write.rooted.adds.nodes
  constructor
  · refine List.mem_filter.2 ⟨mem_of_lookup _ (kept.trans (once.listed_ver mem)), ?_⟩
    dsimp only
    rw [write.rooted.canon, node?_cases wf write.wf.wellFormed nodes (.inl present),
      node?_cases wf write.wf.wellFormed nodes (.inl version)]
    exact (List.mem_filter.1 holder).2
  · rw [write.rooted.canon, write.same.content _ present, memo, content]

end Kernel.DescribeProof
