module

public import Whitefoot.DescribeProof.Expressions.ExchangeMiddle
public import Whitefoot.DescribeProof.Expressions.ThroughFound
public import Whitefoot.DescribeProof.HeldReferences.Access
public import Whitefoot.StateProof.Header.Locations

/-! # A second indirect write at another root [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Writes StateProof.FollowsProof StateProof.Growing StateProof.Extend FormsProof

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {p q base : Place} {y : Owned} {g : Held} {ref root old : String}
  {ty bt : σ.Ty} {t : RefTarget} {steps : Path} {path : SPath}

theorem exchange_other_address (wf : S.WellFormed = true)
    (write : Writes.Wrote S T a w root old bt base p steps (some (.owned y)))
    (memo : evalAll σ w S = evalAll σ v S) (places : w.place = v.place) (took : w.took = v.took)
    (other : t.root ≠ root) (mem : t ∈ S.targetsOf S.nodes.length ref)
    (place : throughPlace σ S v a.store ref t path = some q)
    (chosen : t.selected w (evalAll σ w T) = true)
    (value : contentIn (evalAll σ w T) (T.canon ref) = some g)
    (type : (T.tyOf (T.canon ref)).bind σ.referent = some ty)
    (sel : selectedPlace σ b.store (contentIndex (evalAll σ w T)) ty g (path.canonical T.canon) = some q) :
    throughPlace σ T w b.store ref t path = some q := by
  have holds : w.holds = v.holds := by funext c; unfold SValuation.holds; rw [took]
  have was := (Writes.throughPlace_val places holds memo a.store ref t path).trans place
  obtain ⟨_,_,_,_,typed,_,selected⟩ := HeldReferences.through_parts was
  have has_ := has_of_tyOf typed
  have ok := targetsOf_ok (wellFormed_iff.1 wf) _ _ _ mem
  have hasPath := (known_subscripts (selectedPlace_indexed selected)).2
  have targetPath : ∀ below : SPath, (∀ y ∈ below.subscripts, S.has y = true) →
      ∀ y ∈ SPath.subscripts (below ++ path.canonical S.canon), S.has y = true := by
    intro below each y inside
    rw [subscripts_append] at inside
    rcases List.mem_append.1 inside with inside | inside
    · exact each y inside
    · exact hasPath y inside
  rcases Writes.throughPlace_at was with ⟨plain,found⟩ | ⟨nonplain,within,k,addr⟩
  · refine through_ways chosen value type sel ?_ (by simp [plain])
    rw [plain, ite_eq_left rfl, write.rooted.canon]
    exact exchange_path_other wf write other (targetPath t.path ok.path) found
  · have source : S.has (t.capture.source (S.canon ref)) = true := by
      cases capture : t.capture with
      | element parent below =>
        exact ok.operands parent (List.mem_append_left _ (List.mem_append_left _ (by
          rw [capture]
          exact List.mem_append_right _ List.mem_cons_self)))
      | _ => exact has_
    have below : ∀ y ∈ t.capture.below.subscripts, S.has y = true := by
      intro y inside
      cases capture : t.capture with
      | element parent below =>
        rw [capture] at inside
        exact ok.operands y (List.mem_append_left _ (List.mem_append_left _ (by
          rw [capture]
          exact List.mem_append_left _ inside)))
      | _ => rw [capture] at inside; cases inside
    obtain ⟨ver,hv⟩ : ∃ ver, S.rootVer t.root = some ver := by
      cases hv : S.rootVer t.root with
      | none => simp [heldWithin,hv] at within
      | some ver => exact ⟨_,rfl⟩
    refine through_ways chosen value type sel ?_ ?_
    · rw [nonplain, ite_eq_right (by decide : false ≠ true), write.rooted.canon,write.rooted.rangeSource,
        exchange_range_other wf write (src := S.rangeSource t.root (t.capture.source (S.canon ref)))
          other hv rfl (by simpa only [State.rangeSource,canon_of_has wf source] using source) (targetPath _ below),addr]
      rfl
    apply Bool.or_eq_true_iff.2
    right
    rw [write.rooted.canon]
    obtain ⟨new,now,content,types⟩ := exchange_version wf write other hv
    have parent : (S.projectionOf t.root).bind (contentIn (evalAll σ w T)) =
        (S.projectionOf t.root).bind (contentIn (evalAll σ w S)) := by
      cases here : S.projectionOf t.root with
      | none => rfl
      | some c => exact write.same.content c ((Later.refl wf w).capture here)
    have locs := Locations.locations_in t wf write.wf.wellFormed write.rooted.adds.nodes source
    unfold heldWithin State.writeSource State.rangeSource at within ⊢
    dsimp only at within ⊢
    rw [write.rooted.canon,canon_of_has wf source,locs,write.rooted.projectionOf,now]
    rw [hv, canon_of_has wf source] at within
    simpa only [Option.any_some, parent, write.same.content _ source, write.same.types _ source,
      types, contentValue_eq, content] using within

end Kernel.DescribeProof
