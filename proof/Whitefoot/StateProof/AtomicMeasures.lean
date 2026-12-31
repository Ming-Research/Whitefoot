module

public import Whitefoot.StateProof.ActMeasures
public import Whitefoot.StateProof.Edges

/-! # Atomic entry measures only the fresh read or a constant -/

@[expose] public section


namespace Kernel.StateProof
open Extend Growing ReadMapProof
variable {σ : StateSetting}

private theorem binder_names (x binder : String) (cl : Stated) {r : Rel}
    (shape : StatedShaped cl)
    (checked : cl.checkedValues σ {name := fun y => if y == binder then some x else none} = some (.rel r)) :
    ∀ p ∈ r.valueMeasures, p.1 = x ∨ (σ.constant p.1).isSome = true := by
  cases cl with
  | range => cases (checkedValues_stable checked).1
  | rel rel =>
    apply measured_names (fun y => y = x ∨ (σ.constant y).isSome = true) shape checked
    · intro u hu ordinary
      have valid := checked_reads checked u hu
      simp only [ReadUse.mapped, ordinary] at valid ⊢
      by_cases same : u.root == binder <;> simp [same] at valid ⊢
      exact .inr valid
    · intro u _ sel _ y hy
      obtain ⟨entry,he⟩ := Option.isSome_iff_exists.mp sel
      cases entry <;> simp [ReadUse.mapped, he] at hy

private theorem atomic_names (laws : StateLaws σ) (ty : σ.Ty) (x : String) (c : σ.Carried)
    {r : Rel} (read : State.atomicInvariant? σ ty x c = some (.rel r)) :
    ∀ p ∈ r.valueMeasures, p.1 = x ∨ (σ.constant p.1).isSome = true := by
  unfold State.atomicInvariant? at read
  dsimp only at read
  obtain ⟨_,guarded,checked⟩ := Option.bind_eq_some_iff.mp read
  have ok := of_guard_some guarded
  unfold carriedFormed at ok
  dsimp only at ok
  have shape := shaped_of_formed laws (Option.isNone_iff_eq_none.mp ok)
  exact binder_names x (σ.carriedClause c).1 (σ.carriedClause c).2 shape checked

private theorem atomic_reads (laws : StateLaws σ) (s : State σ)
    (root ver : String) (ty : σ.Ty) (site : String) (wf : s.WellFormed = true)
    (formed : (Act.atomic root ver ty site : Act σ).formedIn s = true) :
    ∀ p, PlainlyRead (s.atomicEntry root ver ty site) p →
      PlainlyRead s p ∨ p.1 = versionReadName ver [] ∨ (σ.constant p.1).isSome = true := by
  simp only [Act.formedIn, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at formed
  let x := versionReadName ver []
  let base := (s.addNode ver (.ver .base) ty).setRoot root ver
  let t := {base with known := base.known.filter (·.1 != root)}
  have old : NoDemand s t := NoDemand.same (addNode_facts s ver _ ty)
  have pre := old.trans (NoDemand.readInto t x root [])
  obtain ⟨_,_,_,eq⟩ := atomic_read_new (root := root) (ty := ty) wf formed.1.1.1.1 formed.1.1.2
  have canon : (t.readInto x root []).canon x = x := by
    change t.readInto x root [] = _ at eq
    rw [eq]
    unfold State.canon
    rw [addTypeFacts_aliases, addNode_aliases,
      show t.aliases = s.aliases from addNode_aliases s ver _ ty, show s.aliases.lookup x = none from formed.1.2]
    rfl
  unfold State.atomicEntry
  dsimp only
  let Q := fun u : State σ => ∀ p, PlainlyRead u p →
    PlainlyRead s p ∨ p.1 = x ∨ (σ.constant p.1).isSome = true
  refine foldl_inv Q _ ?_ _ (fun p hp => .inl (pre p hp))
  rintro u ⟨c,i⟩ _ ih
  change Q (match State.atomicInvariant? σ ty ((t.readInto x root []).canon x) c with
    | some body => u.addRead _ [] body .atomic
    | none => u)
  rw [canon]
  split
  · next body read =>
    unfold State.addRead
    split
    · unfold State.addFact
      split
      · exact ih
      · rintro p ⟨f,hf,plain,r,hr,mem⟩
        rcases List.mem_append.mp hf with early | added
        · exact ih p ⟨f,early,plain,r,hr,mem⟩
        · obtain rfl := List.mem_singleton.mp added
          cases hr
          exact .inr (atomic_names laws ty x c read p mem)
    · exact ih
  · exact ih

theorem atomic_demands (laws : StateLaws σ) (root ver : String) (ty : σ.Ty) (site : String) :
    ActDemands (σ := σ) (.atomic root ver ty site) := by
  intro s u z a b wf formed _ taken output p hp
  rcases atomic_reads laws s root ver ty site wf formed p hp with old | new
  · exact .inl old
  right
  intro n hn name value held
  have wt := wellFormed_iff.mp (Identities.perform_ok laws wf formed).2
  have none := Option.isNone_iff_eq_none.mp (wt.noConst n hn)
  rw [name] at none
  have binder := new.resolve_right (by simp [none])
  have fresh : s.has n.name = false := by
    rw [name,binder]
    simp only [Act.formedIn, Bool.and_eq_true, Bool.not_eq_true'] at formed
    exact formed.1.1.2
  obtain ⟨f,hf,_,r,hr,mem⟩ := hp
  have reads := (wt.facts f hf).reads
  rw [hr] at reads
  have valid := List.all_eq_true.mp reads p.1 (mem_rel_names.mpr ⟨_,valueMeasures_mem mem,rfl⟩)
  rw [Bool.or_eq_true] at valid
  have val := valid.resolve_right (by simp [none])
  rw [← name] at val
  rw [← output.2 _ val] at held
  obtain ⟨_,_,_,_,_,_,_,_,newNodes,_⟩ := taken
  have typed := (newNodes n hn fresh).2 _ held
  simp only [typedHeld, Bool.and_eq_true] at typed
  exact typed.2

end Kernel.StateProof
