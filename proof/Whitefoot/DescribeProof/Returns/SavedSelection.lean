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
