import Whitefoot.DescribeProof.Forms.Leaving
import Whitefoot.DescribeProof.Since

/-!
# What a row's end leaves for its edge (part L8, #2025)

A row went on by an edge (`Going`): the edge's first acts lead to an arrival,
and the roots that leave scope end it. The machine after the row holds more and
less than that arrival: the row fills hidden bindings and keeps what only acts
name nowhere (`RowLeaves.beside`), and its strand still owes the release of what
the ended bindings held. The state after the whole edge has none of these roots.
So the two stores agree at every place it reads, and its versions follow the
machine's (`end_reads`). The state before the roots leave has at each ordinary
root what the moment's store holds (`end_holds`).
-/

namespace Kernel

namespace FormsProof

open StateProof StrandLocal DescribeProof

/-! ## Emptied places -/

section Emptied

variable {Z : Root → Prop} {s t : Store}

theorem sameOn_setRoot (h : SameOn Z s t) (r : Root) (w : Option Held) :
    SameOn Z (s.setRoot r w) (t.setRoot r w) := by
  refine ⟨fun q hq => ?_, fun a n hn => ?_⟩
  · by_cases e : q = r
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact h.root q hq
  · have acts : ∀ u : Store, (u.setRoot r w).acts = u.acts := fun u => by cases w <;> rfl
    rw [acts, acts]
    exact h.act a n hn

/-- A place under a root `Z` does not name can be emptied. -/
theorem sameOn_empty_off {p : Place} (off : ¬ Z p.root) : SameOn Z s ((s.put p none).getD s) := by
  rw [put_eq]
  cases leftAt (s.root? p.root) p.path none with
  | none => exact .refl s
  | some w =>
    show SameOn Z s (s.setRoot p.root w)
    refine ⟨fun q hq => Store.root?_setRoot_other _ _ fun e => off (e ▸ hq), fun a n _ => ?_⟩
    have acts : (s.setRoot p.root w).acts = s.acts := by cases w <;> rfl
    rw [acts]

theorem sameOn_empty (h : SameOn Z s t) (p : Place) :
    SameOn Z ((s.put p none).getD s) ((t.put p none).getD t) := by
  by_cases on : Z p.root
  · rw [put_eq, put_eq, h.root p.root on]
    cases leftAt (s.root? p.root) p.path none with
    | none => exact h
    | some w => exact sameOn_setRoot h p.root w
  · have back : SameOn Z ((s.put p none).getD s) s :=
      ⟨fun r hr => ((sameOn_empty_off on).root r hr).symm, fun a n hn => ((sameOn_empty_off on).act a n hn).symm⟩
    exact (back.trans h).trans (sameOn_empty_off on)

/-- Of the places to empty, those under roots `Z` does not name can be left. -/
theorem sameOn_emptied {α : Type} (f : α → Place) (keep : α → Bool) : ∀ (l : List α) {s t : Store}, SameOn Z s t →
    (∀ x ∈ l, keep x = false → ¬ Z (f x).root) →
      SameOn Z (s.emptied ((l.filter keep).map f)) (t.emptied (l.map f))
  | [], _, _, h, _ => h
  | x :: l, s, t, h, off => by
    have rest : ∀ y ∈ l, keep y = false → ¬ Z (f y).root := fun y hy => off y (List.mem_cons_of_mem x hy)
    cases kept : keep x with
    | true =>
      rw [List.filter_cons_of_pos kept]
      exact sameOn_emptied f keep l (sameOn_empty h (f x)) rest
    | false =>
      rw [List.filter_cons_of_neg (by rw [kept]; exact Bool.false_ne_true)]
      exact sameOn_emptied f keep l (h.trans (sameOn_empty_off (off x List.mem_cons_self kept))) rest

/-- The places of the consumptions a strand owes. -/
theorem owed_at (r : StrandReach) (gone : List Root) (rel : List (Place × (Owned → List ObjId))) :
    (RowEvent.accesses (owedConsumes r gone rel)).map (·.place) =
      (rel.filter fun x => !gone.contains x.1.root).map fun x => x.1.redirectBy r.redirect := by
  unfold owedConsumes
  generalize (rel.filter fun x => !gone.contains x.1.root) = l
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x.1.redirectBy r.redirect :: ·) ih

/-- A store with only the owed consumptions made, and one with every release
made, hold the same but at the bindings that ended. -/
theorem owed_beside {r : StrandReach} (plain : r.redirect = []) {act : ActId} {names : List String} {gone : List Root}
    {rel : List (Place × (Owned → List ObjId))} (ended : ∀ x ∈ gone, x ∈ names.map (Root.binding act)) (t : Store) :
    Beside act names (t.emptied ((RowEvent.accesses (owedConsumes r gone rel)).map (·.place)))
      (t.emptied (rel.map (·.1))) := by
  rw [owed_at, plain]
  refine sameOn_emptied (·.1) _ rel (.refl t) fun x _ out on => ?_
  have there : gone.contains x.1.root = true := by simpa using out
  obtain ⟨n, hn, eq⟩ := List.mem_map.1 (ended _ (List.contains_iff_mem.1 there))
  exact on n hn eq.symm

end Emptied

/-! ## Roots leave the state -/

section Left

variable {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {v : SValuation}

theorem leaves_cover : ∀ (gone : List String) {st : State σ}, CoversUnder σ st a v →
    CoversUnder σ (st.applyAll (gone.map Act.leave)) a v
  | [], _, h => h
  | r :: gone, _, h => leaves_cover gone (leave_covers_at r h)

/-- A root of the function's own is one still after another has left. -/
theorem leave_own {root r : String} (own : st.formal? r = none) : (st.leave root).formal? r = none := by
  by_cases same : r = root
  · rw [formal?_eq, same]
    have known : (st.leave root).known.lookup root = none := RelSubst.lookup_filter_self root st.known
    rw [known, ite_self]
  · rw [leave_formal? same, own]

theorem leaves_follow : ∀ (gone : List String) {st : State σ}, (∀ x ∈ gone, st.formal? x = none) →
    versionsFollow σ st v a = true → versionsFollow σ (st.applyAll (gone.map Act.leave)) v a = true
  | [], _, _, h => h
  | r :: gone, _, own, h =>
    leaves_follow gone (fun x mem => leave_own (own x (List.mem_cons_of_mem r mem)))
      (versions_leave (own r List.mem_cons_self) h)

end Left

/-! ## The arrival and the machine after the row -/

section End

variable {P : Type} {σ : StateSetting} {m : Machine P} {s : StrandId} {act : ActId} {acc owed : List RowEvent}
  {t : Store} {st : State σ} {a : ArrivalAt σ} {extra aside : List String} {v : SValuation}

variable (st act a) in
/-- No root of the state is placed at the binding of another name: a root of the
function's own is at its own binding or an object's state, and what a reference
parameter refers to is outside the activation. -/
def OwnPlaces : Prop :=
  ∀ r ∈ st.roots, ∀ p, a.place r.1 = some p → ∀ x, p.root = .binding act x → r.1 = x

private theorem held_same (o : Option Held) : sameHeld o o = true := by
  cases o with
  | none => rfl
  | some h => cases h <;> simp [sameHeld, Held.same]

/-- The arrival has at each ordinary root what the row's store holds with the
owed consumptions made, where that store holds nothing at a root only acts have
(`empty`) and no valid reference in it selects a place of a hidden binding
(`away`). -/
theorem end_holds (left : RowLeaves m s act acc t st a extra aside owed) (places : OwnPlaces st act a)
    (empty : ∀ x ∈ aside, ActsOnly x →
      (t.emptied ((RowEvent.accesses owed).map (·.place))).root? (.binding act x) = none)
    (away : ∀ p h, (t.emptied ((RowEvent.accesses owed).map (·.place))).get? p = some h →
      σ.refValid a.history p.root = true → ∀ q ∈ heldPlaces h, ∀ x ∈ aside, q.root ≠ .binding act x) :
    Reader.holdsAt st (t.emptied ((RowEvent.accesses owed).map (·.place))) a = true := by
  have beside := left.beside
  revert empty away beside
  generalize t.emptied ((RowEvent.accesses owed).map (·.place)) = T
  intro empty away beside
  have same : ∀ q : Place, (∀ x ∈ aside, q.root ≠ .binding act x) → a.store.get? q = T.get? q := fun q off =>
    (beside.get? q.path off).symm
  simp only [Reader.holdsAt, List.all_eq_true, Bool.or_eq_true, Option.all_eq_true, Bool.and_eq_true]
  intro r mem
  refine .inr fun p at_ h found => ?_
  have off : ∀ x ∈ aside, p.root ≠ .binding act x := by
    intro x hx e
    rcases left.apart x hx with ⟨only, _⟩ | none_
    · have none_ : T.root? p.root = none := by
        rw [e]
        exact empty x hx only
      rw [FrameStep.get?_of_root?_none none_] at found
      cases found
    · exact none_ r mem (places r mem p at_ x e)
  refine ⟨by rw [same p off, found]; exact held_same _, ?_⟩
  by_cases valid : σ.refValid a.history p.root = true
  · exact .inr fun q sel => by
      rw [same q (away p h found valid q sel)]
      exact held_same _
  · exact .inl (by simpa using valid)

/-- The roots the state has after the edge are placed at none of the bindings
where the stores can differ. -/
theorem end_placed {own roots : List String} (apart : ∀ x ∈ aside, (ActsOnly x ∧ x ∈ extra) ∨ ∀ r ∈ st.roots, r.1 ≠ x)
    (hidden : ∀ x ∈ own, ∀ y ∈ st.roots, y.1 ≠ x) (places : OwnPlaces st act a) :
    ∀ r ∈ (st.applyAll ((extra ++ roots).map Act.leave)).roots, ∀ p, a.place r.1 = some p →
      ∀ x ∈ aside ++ (own ++ roots), p.root ≠ .binding act x := by
  intro r mem p at_ x hx e
  rw [leaves_roots, List.mem_filter] at mem
  obtain ⟨mem, off⟩ := mem
  have off : r.1 ∉ extra ++ roots := fun there => by
    have off : (!(extra ++ roots).contains r.1) = true := off
    rw [List.contains_iff_mem.2 there] at off
    cases off
  have it := places r mem p at_ x e
  rcases List.mem_append.1 hx with hx | hx
  · rcases apart x hx with ⟨_, hx⟩ | none_
    · exact off (List.mem_append_left _ (it ▸ hx))
    · exact none_ r mem it
  · rcases List.mem_append.1 hx with hx | hx
    · exact hidden x hx r mem it
    · exact off (List.mem_append_right _ (it ▸ hx))

variable {own roots : List String} {store : Store}

/-- What the state reads after the edge is the same in the arrival's store and in
the machine's with its releases done, and its versions follow the second. -/
theorem end_reads (cover : CoversUnder σ st a v) (follows : versionsFollow σ st v a = true)
    (kept : Beside act (aside ++ (own ++ roots)) a.store store)
    (apart : ∀ x ∈ aside, (ActsOnly x ∧ x ∈ extra) ∨ ∀ r ∈ st.roots, r.1 ≠ x)
    (hidden : ∀ x ∈ own, ∀ y ∈ st.roots, y.1 ≠ x) (places : OwnPlaces st act a)
    (formal : ∀ x ∈ extra ++ roots, st.formal? x = none) :
    Untouched σ (st.applyAll ((extra ++ roots).map Act.leave)) v a { a with store } ∧
      versionsFollow σ (st.applyAll ((extra ++ roots).map Act.leave)) v { a with store } = true := by
  have covers := leaves_cover (extra ++ roots) cover
  have placed := end_placed (own := own) (roots := roots) apart hidden places
  refine ⟨Others.untouched_of_kept (a' := { a with store }) kept
    (fun x _ _ _ => (kept.root (.constant x) fun _ _ e => nomatch e).symm) covers placed, ?_⟩
  rw [Others.versionsFollow_same (a' := { a with store }) rfl rfl kept covers placed]
  exact leaves_follow _ formal follows

end End

end FormsProof

end Kernel
