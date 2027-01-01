module

public import Whitefoot.DescribeProof.HeldReferences.Next

/-!
# Restricting the witness to surviving store roots

At a merge the state can lose some bindings. Keeping the whole store
root of each remaining binding preserves both the places of a target
and the test for a word with no reachable place below it.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing ReferencesSelect

variable {σ : StateSetting} {S : State σ} {a : ArrivalAt σ} {v : SValuation}
  {A : Place → σ.Ty → Prop}

/-- The store roots at which the state has a binding or a capture. -/
def Retains (S : State σ) (a : ArrivalAt σ) (k : Root) : Prop :=
  ∃ r ver p, (r, ver) ∈ S.roots ∧ a.place r = some p ∧ p.root = k

def retainedPlaces (S : State σ) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop)
    (x : Place) (t : σ.Ty) : Prop := A x t ∧ Retains S a x.root

theorem word_retained {x : Place} (keep : Retains S a x.root) :
    Wordlike σ a.store (retainedPlaces S a A) x ↔ Wordlike σ a.store A x := by
  constructor
  · rintro word y ty ⟨u, tu, hu, way⟩
    refine Bool.eq_false_iff.2 fun over => ?_
    have eq := (covers_iff.1 (ledFrom_covers way)).1.symm.trans (covers_iff.1 over).1
    have old := word y ty ⟨u, tu, ⟨hu, eq.symm ▸ keep⟩, way⟩
    rw [over] at old
    cases old
  · rintro word y ty ⟨u, tu, hu, way⟩
    exact word y ty ⟨u, tu, hu.1, way⟩

theorem placed_retained {x : Place × σ.Ty} (keep : Retains S a x.1.root) (one : Placed σ a.store A x) :
    Placed σ a.store (retainedPlaces S a A) x :=
  one.imp (fun h => ⟨h, keep⟩) (WordBeside.map fun y over =>
    (word_retained (show Retains S a y.root from (covers_iff.1 over).1 ▸ keep)).2)

theorem settled_retained (cover : CoversUnder σ S a v) {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (was : Settled σ S v a.store A tg h ty) : Settled σ S v a.store (retainedPlaces S a A) tg h ty := by
  obtain ⟨p, ver, hp, hv, inside⟩ := target_root cover was.at_
  have keep : ∀ x, x ∈ heldPlaces h → Retains S a x.root := fun x hx =>
    ⟨tg.root, ver, p, mem_of_lookup _ hv, hp, (inside x (.inr hx)).symm⟩
  have above : ∀ y : Place, (∃ x ∈ anchors h, y.covers x = true) → Retains S a y.root := by
    rintro y ⟨x, hx, over⟩
    exact ⟨tg.root, ver, p, mem_of_lookup _ hv, hp, (inside x (.inl hx)).symm.trans (covers_iff.1 over).1⟩
  refine ⟨was.at_, fun x hx => placed_retained (keep _ (places_held hx)) (was.places x hx),
    fun x hx word => was.word x hx ((word_retained (keep _ (places_held hx))).1 word), ?_, ?_, was.fixed⟩
  · rintro q k t parent place root typed at_ y hy ⟨x, hx, over⟩
    exact placed_retained ⟨tg.root, ver, p, mem_of_lookup _ hv, hp,
      (inside x hx).symm.trans (covers_iff.1 over).1⟩
      (was.base q k t parent place root typed at_ y hy ⟨x, hx, over⟩)
  · intro par way t g cap ref hg y hy over
    exact placed_retained (above _ over) (was.source par way t g cap ref hg y hy over)

/-- All the places of a passed reference lie at the formal's store root. -/
theorem passed_retained (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {r ver : String} {d : FormalReads} {p : Place} {g : Held}
    (mem : (r, ver) ∈ S.roots) (formal : S.formal? r = some d)
    (entry : S.rootVer d.parameter = some (entryVerName d.parameter))
    (ordinary : S.formal? d.parameter = none) (place : a.place d.parameter = some p)
    (capture : a.capture d = some g) {x : Place} (hx : x ∈ heldPlaces g) : Retains S a x.root := by
  have root := mem_of_lookup _ entry
  obtain ⟨_, there⟩ := ordinary_held cover root ordinary place
  obtain ⟨q, h, _, at_, _, given, typed⟩ := formal_captured cover mem formal
  rw [← there (has_of_isVer (wf_rootVer wf _ root))] at given
  unfold ArrivalAt.capture at capture
  rw [place] at capture
  have same : h = g := Option.some.inj (given.symm.trans capture)
  subst g
  exact ⟨r, ver, q, mem, at_, (Others.captured_roots typed x hx).symm⟩

end Kernel.DescribeProof.HeldReferences
