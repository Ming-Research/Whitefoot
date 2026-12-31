module

public import Whitefoot.DescribeProof.HeldReferences.NumberTracking
public import Whitefoot.DescribeProof.HeldReferences.WriteTyped
public import Whitefoot.DescribeProof.SavedPlaces.Written

/-! # Saved table operands across a later whole binding move -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Growing StateProof.Extend StateProof.SavedInput HeldReferences SavedPlaces

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v w : SValuation}

/-- A consumed binding has an empty path. Thus a place spared by the
consumption cannot contain the write either. -/
private theorem move_preserves_type {p : Place} {s t : Store} {ty : σ.Ty} {g : Held}
    (whole : p.path = []) (put : s.put p none = some t) (safe : Spares p none (some g))
    (was : ReferentThere σ s ty g) : ReferentThere σ t ty g := by
  refine referent_move was ?_
  intro x mem z found typed
  have off := safe.out rfl g rfl x.1 (.inr (places_held mem))
  have below : x.1.covers p = false := Bool.eq_false_iff.2 fun over => by
    have eq := root_covered whole over
    rw [eq, covers_self] at off
    cases off
  have apart : p.overlaps x.1 = false := by simp [Place.overlaps, off, below]
  exact ⟨z, (ownedAt_put put apart).trans found, typed⟩

/-- Carry the particular saved name even though the move clears
`madeNext`. The event is checked for the value read at that name. -/
theorem table_move (laws : StateLaws σ) (wf : S.WellFormed = true) (params : FormalTypes S)
    {r ver x : String} {g : Held} {A : Place → σ.Ty → Prop}
    (formed : (Act.write r [] .consumed ver).formedIn S = true)
    (ordinary : S.formal? r = none)
    (cover : CoversUnder σ S a v) (al : AliveNumbers S v a A) (types : HeldReferences.TypedAt S v a)
    (caps : Captured S v a) (has : S.has x = true) (tracked : TracksEither S v a.store A x)
    (typed : TypedName S v a.store x) (named : NamedValue S v a x)
    (read : contentIn (evalAll σ v S) x = some g)
    (safe : ∀ ev, (Act.write r [] .consumed ver : Act σ).ends S v a = some ev → g.endedBy ev = false)
    (taken : ActTaken σ S v a b (.write r [] .consumed ver))
    (output : ActOutput S (.write r [] .consumed ver) v w)
    (after : CoversUnder σ (S.perform (.write r [] .consumed ver)) b w)
    (capsT : Captured (S.perform (.write r [] .consumed ver)) w b) :
    TypedName (S.perform (.write r [] .consumed ver)) w b.store x ∧
      NamedValue (S.perform (.write r [] .consumed ver)) w b x := by
  obtain ⟨p, y, valid, under, gives, put, same, attr, _, _, _, alike, _⟩ := taken
  obtain rfl : y = none := gives
  obtain ⟨_, _, _, whole, _⟩ := write_place laws wf params formed cover al types valid under attr alike
  have empty := whole rfl ordinary
  have spared : Spares p none (some g) := by
    apply spares_of_event (w := .consumed) (fun _ => rfl)
    exact safe _ (congrArg (Option.map (WriteKind.consumed.event ·)) under)
  have well := wellFormed_iff.1 wf
  obtain ⟨adds, wellT⟩ := perform_addsWF laws well _ formed
  have wt := wellT.wellFormed
  have there : TypedName (S.perform (.write r [] .consumed ver)) w b.store x := by
    refine typed_name_move wf wt adds.nodes output.1 has ?_
    intro h t el content type refer known
    obtain rfl := Option.some.inj (read.symm.trans content)
    exact move_preserves_type empty put spared (typed _ t el content type refer known)
  have place : w.place = v.place := after.2.1.trans (same.2.1.trans cover.2.1.symm)
  have took : w.took = v.took := after.1.trans (same.2.2.1.trans cover.1.symm)
  have he := FollowsProof.evalAll_kept well output.1
  have coverW := FollowsProof.coversUnder_same he took place cover
  obtain ⟨_, _, _, _, W⟩ :=
    Writes.write_wrote laws wf coverW formed he place under (c := none) rfl (fun e => nomatch e) put
  refine ⟨there, NamedValue.carry (fun h => Spares p none (some h)) wf wt adds.nodes output.1 took
    ?_ has tracked there ?_ named⟩
  · intro z t h el hz survives _ holds n
    exact (n.quiet wf wf (.refl S) output.1 place hz).wrote wf W coverW after
      (caps.quiet wf wf (.refl S) output.1) capsT put hz survives holds
  · intro h content _ _
    obtain rfl := Option.some.inj (read.symm.trans content)
    exact spared

end Kernel.DescribeProof.Returns
