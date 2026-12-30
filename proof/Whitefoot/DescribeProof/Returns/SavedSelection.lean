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
  obtain ⟨names, indices⟩ := known_subscripts (selectedPlace_indexed saved)
  have sameRef := carried.names ref (known_of_content held)
  have samePath : path.canonical T.canon = path.canonical S.canon :=
    canonical_alike path fun y mem => carried.names y (names y mem)
  rw [sameRef, samePath, carried.content known, carried.type known]
  refine ⟨held, type, ?_⟩
  rw [selectedPlace_congr fun y mem => carried.index (indices y mem)]
  refine selected_same_from saved ?_
  intro p el tp tail a r start here steps eq ne
  obtain ⟨b, there, heads, slots, leaf⟩ := walk p el tp tail a r start here steps eq ne
  exact ⟨b, there, walk_same tail a b el tp r heads slots leaf steps⟩

theorem saved_selection (carried : Carried S T v w)
    (held : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (type : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    (saved : selectedPlace σ before (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) = some dest)
    (walk : SavedWalk σ before after (contentIndex (evalAll σ v S)) ty h (path.canonical S.canon) dest)
    (selected : throughPlace σ T w after ref target path = some q) : q = dest := by
  have atReturn := selected_after_update carried held type saved walk
  exact Option.some.inj ((selected_through atReturn.1 atReturn.2.1 selected).symm.trans atReturn.2.2)

/-- The saved result lies under an entry of this parameter at the
calling turn. The standing of the entry in the returned store is separate. -/
theorem selected_result_entry {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
    {i j n : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
    {o : OverlapAt R.BodyTy} {q : SPt} {before after first rest : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {initial state : State (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {strand : Strand SourcePt}
    {act : ActId} {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {dest : Place}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events ctl)
    {tail : Row SourcePt} {acc : List RowEvent} {atTail : Store}
    (reached : RowPrefix strand.reach (Code.rowAt (R.code src) g.point g.act) made.store tail atTail acc)
    (update : UpdateTail dest tail) (returns : ∀ name vs status z, ctl ≠ .endExecution name vs status z)
    (node : OwnWriteApart.NodeRow R w src made g i j body fn view n o)
    (at_ : ArgumentsAt R src made earlier s g q before info after initial inputs a1 args)
    {ref path kind ver} (cut : after = first ++ .through ref path kind ver :: rest)
    (atCut : state = (callContinuation (R.setting src) (initial.applyAll before) info).applyAll first)
    {u : SValuation} {t : RefTarget} {d : FormalReads}
    (only : (state.targetsOf state.nodes.length ref).filter
      (RefTarget.selected u (evalAll (R.setting src) u state)) = [t])
    (formal : state.formal? t.root = some d)
    {firstState : State (R.setting src)} {firstVal : SValuation} {fromStore toStore : Store}
    {base : Held} {baseTy : (R.setting src).Ty} {result : Place}
    (carried : Carried firstState state firstVal u)
    (held : contentIn (evalAll (R.setting src) firstVal firstState) (firstState.canon ref) = some base)
    (type : (firstState.tyOf (firstState.canon ref)).bind (R.setting src).referent = some baseTy)
    (saved : selectedPlace (R.setting src) fromStore (contentIndex (evalAll (R.setting src) firstVal firstState))
      baseTy base (path.canonical firstState.canon) = some dest)
    (walk : SavedWalk (R.setting src) fromStore toStore (contentIndex (evalAll (R.setting src) firstVal firstState))
      baseTy base (path.canonical firstState.canon) dest)
    (selected : throughPlace (R.setting src) state u toStore ref t path = some result) :
    result = dest ∧ ∃ e ∈ fn.boundary.row, e.cat = .writes ∧ e.root = d.parameter ∧
      ∃ z ∈ (w.realization src).placesAt made g (w.views.name i) n ⟨.refParam e.root, e.steps⟩,
        z.covers result = true := by
  letI := R.bodyTypes src
  have single := update_destination row reached update returns
  have eq := saved_selection carried held type saved walk selected
  obtain ⟨p, written, root, _, _, cuts⟩ :=
    selected_result_cuts h free so row single node at_ cut atCut only formal
  refine ⟨eq, ?_⟩
  rw [eq]
  exact declared_result node.eff2 node.bound written root cuts

end Kernel.DescribeProof.Returns
