module

public import Whitefoot.DescribeProof.Expressions.ExchangeDestination
public import Whitefoot.DescribeProof.Expressions.ExchangeOther
public import Whitefoot.DescribeProof.Expressions.ExchangeKept
public import Whitefoot.DescribeProof.Expressions.ExchangeListing
public import Whitefoot.DescribeProof.Expressions.LaterUses
public import Whitefoot.DescribeProof.HeldReferences.Apart
public import Whitefoot.DescribeProof.HeldReferences.NumberThrough

/-! # The targets of the two writes before the first one [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q base : Place} {x y : Owned} {g : Held} {ref root old : String}
  {bt : σ.Ty} {steps : Path} {l r : PlaceAt} {right ver : String} {op : Act σ}
  {prior out : SValuation → Prop} {A : Place → σ.Ty → Prop}

/-- The second write checks writability on the targets already selected
before the first write. -/
theorem exchange_second_writable (laws : StateLaws σ) (wf : S.WellFormed = true)
    (form : op.formedIn S = true) (via : r.through = some ref) {last leftName : String}
    (formed : (Act.through ref r.path (.value leftName) last : Act σ).formedIn (S.perform op) = true)
    {tr : σ.Ty} (typed : S.tyOf (S.canon ref) = some tr) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    t.writable = true := by
  have made : r.writing leftName last = some (.through ref r.path (.value leftName) last : Act σ) := by
    simp only [PlaceAt.writing,via]
  exact exchange_writable laws wf made (before := [op]) (by simp [State.actsFormed,form])
    formed via typed one

/-- The write path follows from the first act alone. Neither case uses
the second act's execution. -/
theorem exchange_first_reached (laws : StateLaws σ) (wf : S.WellFormed = true)
    (alive : AliveNumbers S v a A) (made : l.writing right ver = some op)
    (formed : op.formedIn S = true) (taken : ActsTaken σ S [op] a b prior out)
    (given : prior v) (cv : CoversUnder σ S a v) (dest : l.Is S a v p) :
    ∃ tp, HeldReferences.Reached σ a.store A p tp := by
  obtain ⟨batch,fresh,step⟩ := prepare_one taken v given cv
  unfold PlaceAt.writing at made
  split at made
  · rename_i name via
    cases made
    obtain ⟨t,z,_,_,_,one,_,found,_,_,_,attr,_⟩ := step
    obtain ⟨⟨target,only,place⟩,valid,resolves⟩ := dest.2 name via
    rw [evalAll_supply v S batch fresh] at one
    have eq : [target] = [t] := only.symm.trans one
    cases eq
    rw [throughPlace_supply fresh,place] at found
    cases found
    obtain ⟨_,_,_,_,typed,_⟩ := HeldReferences.through_parts place
    exact number_through_led laws wf cv alive (has_of_tyOf typed) resolves.write
      (placesKnown_act (path := l.path) rfl formed) (.inl valid) only place (through_writable formed only) attr
  · obtain ⟨name,at_,rfl⟩ := Option.map_eq_some_iff.1 made
    obtain ⟨z,_,valid,found,_,_,_,attr,_,_,_,alike,_⟩ := step
    rw [placeUnder_supply fresh,(dest.1 name at_).1] at found
    cases found
    rw [leadsAlike_supply fresh] at alike
    exact write_led wf alive cv formed valid (dest.1 name at_).1 attr alike

end Kernel.DescribeProof
