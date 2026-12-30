import Whitefoot.DescribeProof.Returns.UpdateDestination
import Whitefoot.DescribeProof.Expressions.TargetReads
import Whitefoot.DescribeProof.Expressions.StaysFound
import Whitefoot.DescribeProof.WaysKept.Walks

/-!
# Comparing a saved destination with a successful continuation selection
-/

namespace Kernel.DescribeProof.Returns

open StateProof FormsProof WaysKept

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {before after : Store}
  {ref : String} {path : SPath} {ty : σ.Ty} {h : Held} {dest q : Place} {target : RefTarget}

/-- Only walks below a reference or a selected range element need
storage evidence. A moved leaf may still have room in its parent. -/
def SavedWalk (σ : StateSetting) (before after : Store) (idx : String → Option Int)
    (ty : σ.Ty) (h : Held) (path : SPath) (dest : Place) : Prop :=
  ∀ p el tp tail a r, WalkStart σ idx ty h path p el tail → ownedAt before p = some a →
    walkPath σ idx a el tail = some (r, tp) → dest = p.below r → tail ≠ [] →
    ∃ b, ownedAt after p = some b ∧ HeadsAbove a b r ∧ SlotsAbove σ el a b r ∧
      ((a.at? r).isSome = true → (b.at? r).isSome = true ∨ ReferencesSelect.room a r = true)

/-- Transport just the reference and the indices actually used by
the first operand. No assumption relates unused inputs or histories. -/
theorem selected_after_update (carried : Carried S T v w)
    (sameRef : T.canon ref = S.canon ref) (samePath : path.canonical T.canon = path.canonical S.canon)
    (held : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (saved : selectedPlace σ before (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) = some dest)
    (walk : SavedWalk σ before after (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) dest) :
    contentIn (evalAll σ w T) (T.canon ref) = some h ∧
    (T.tyOf (T.canon ref)).bind σ.referent = some ty ∧
    selectedPlace σ after (contentIndex (evalAll σ w T)) ty h (path.canonical T.canon) = some dest := by
  have known : S.has (S.canon ref) = true := by
    obtain ⟨_, mem, name⟩ := node_of_content held
    rw [← name]
    exact has_of_mem mem
  obtain ⟨_, indices⟩ := known_subscripts (selectedPlace_indexed saved)
  rw [sameRef, samePath, carried.content known, carried.type known]
  refine ⟨held, type, ?_⟩
  rw [selectedPlace_congr fun y mem => carried.index (indices y mem)]
  refine selected_same_from saved ?_
  intro p el tp tail a r start here steps eq ne
  obtain ⟨b, there, heads, slots, leaf⟩ := walk p el tp tail a r start here steps eq ne
  exact ⟨b, there, walk_same tail a b el tp r heads slots leaf steps⟩

theorem saved_selection (carried : Carried S T v w)
    (sameRef : T.canon ref = S.canon ref) (samePath : path.canonical T.canon = path.canonical S.canon)
    (held : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (saved : selectedPlace σ before (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) = some dest)
    (walk : SavedWalk σ before after (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) dest)
    (selected : throughPlace σ T w after ref target path = some q) : q = dest := by
  have atReturn := selected_after_update carried sameRef samePath held type saved walk
  exact Option.some.inj ((selected_through atReturn.1 atReturn.2.1 selected).symm.trans atReturn.2.2)

end Kernel.DescribeProof.Returns
