import Whitefoot.DescribeProof.Forms.AsideParts
import Whitefoot.DescribeProof.Forms.ArmEdges
import Whitefoot.DescribeProof.InPlaceTest

/-!
# The selected arm of an operation used as a scrutinee

The argument acts belong to the call. The arm fact, payload reads and
declarations belong to its continuation. Use the arm table from #2122
without assuming that evaluation of the scrutinee has no declared call.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
  {src : Source} {fn : SourceFn} {name : String} {pos : SPos} {caller : Option SiteCaller}
  {stmt cond : Tree} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}

def operationArms (prm : RowParams) (src : Source) (stmt : Tree) (pos : SPos) (v : String) :
    List (List (Act σ) × List String) :=
  armedSteps prm src stmt pos (fun tag => s!"{pos}.{0} {tag}") [] v (some (.value (binderName "%scrutinee" pos) v))

theorem match_call_edges (kind : testKind? stmt = some "match_stmt")
    (expr : ((valueForm? stmt).getD stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp src fn.name cond = some dc) (here : dc.endsRow = false)
    (existsEdge : stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel ≠ []) :
    let pt : SourcePt := ⟨name, pos, 0, caller⟩
    ∃ (acts : List (Act σ)) (info : CallInfo σ), info.resultTy = dc.decl.resultTy ∧
      stmtEdges prm sp src fn pt stmt rd fuel =
        (operationArms (σ := σ) prm src stmt pos info.result).zipIdx.flatMap fun ((steps, established), k) =>
          mkEdge fn pt established k
            (testTarget posInfo fn pos 0 established stmt k (testEdge fn.body pos stmt (followingWith fn.body pos) k))
            acts (some { info, after := steps, applies := dc.applies }) [] := by
  intro pt
  cases found : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
  | none =>
    apply False.elim
    apply existsEdge
    simp only [stmtEdges, early0, kind, Option.getD_some, expr, decl, here, Bool.false_eq_true, ↓reduceIte, found]
    apply List.flatMap_eq_nil_iff.2
    rintro ⟨⟨_, _⟩, _⟩ _
    rfl
  | some pair =>
    obtain ⟨acts, info⟩ := pair
    have names : info.result = s!"{pos}.0 {"result"}" ∧ info.resultTy = dc.decl.resultTy := by
      unfold callInfoOf callInfoBy at found
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 found
      cases eq
      exact ⟨rfl, rfl⟩
    refine ⟨acts, info, names.2, ?_⟩
    simp only [pt, stmtEdges, early0, kind, Option.getD_some, expr, decl, here, Bool.false_eq_true,
      ↓reduceIte, found, Nat.reduceBEq, List.append_nil, names.1] <;> rfl

/-- The selected ordinal supplies the entire ordered payload walk and
the roots established by that same arm. The target includes any phase
needed to leave scopes. -/
theorem selected_call_arm (kind : testKind? stmt = some "match_stmt")
    (expr : ((valueForm? stmt).getD stmt).kids.find? (·.prod == "expr") = some cond)
    (decl : declaredCall? prm sp src fn.name cond = some dc) (here : dc.endsRow = false)
    (self : stmt.stmt = stmt) (loops : stmt.prod ≠ "for_stmt") (holds : stmt.prod ≠ "atomic_stmt")
    (existsEdge : stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ stmt rd fuel ≠ [])
    {k : Nat} {w : Owned} (fits : SelectsArm σ prm src (armsOf stmt) dc.decl.resultTy w)
    (selected : selectArm prm src (armsOf stmt) w = .ok k) {q : Arrival}
    (stays : leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : leavingRootsBy posInfo fn pos 0 pos (leavePhase k) ((boundIn stmt k (pos ++ [k])).map (·.2)) = [])
    (chosen : testTarget posInfo fn pos 0 ((boundIn stmt k (pos ++ [k])).map (·.2)) stmt k
      (testEdge fn.body pos stmt (followingWith fn.body pos) k) = some q) :
    let pt : SourcePt := ⟨name, pos, 0, caller⟩
    let established := (boundIn stmt k (pos ++ [k])).map (·.2)
    ∃ (info : CallInfo σ) pats arm (steps : List (Act σ)) hold drop zs,
      info.resultTy = dc.decl.resultTy ∧ (armsOf stmt).mapM (patternOf prm src) = some pats ∧
      (armsOf stmt)[k]? = some arm ∧
      ArmAdds stmt pos (fun tag => s!"{pos}.{0} {tag}") [] info.result
        (some (.value (binderName "%scrutinee" pos) info.result)) pats arm k hold drop zs (steps, established) ∧
      ∃ e ∈ stmtEdges prm sp src fn pt stmt rd fuel,
        e.dst = { fn := name, pos := q.1.1, phase := q.1.2 } ∧
        e.call = some { info, after := steps, applies := dc.applies } ∧ e.exit = none := by
  intro pt established
  obtain ⟨acts, info, typed, table⟩ := match_call_edges kind expr decl here existsEdge
  have nonempty : operationArms (σ := σ) prm src stmt pos info.result ≠ [] := by
    intro empty
    rw [empty] at table
    exact existsEdge table
  unfold operationArms at nonempty
  obtain ⟨pats, patterns, allArms, details⟩ := armed_at self loops holds nonempty
  obtain ⟨arm, _, atArm, _⟩ := selected_says patterns fits selected
  obtain ⟨⟨steps, roots⟩, at_⟩ := allArms k arm atArm
  obtain ⟨a, hold, drop, zs, found, adds⟩ := details k _ at_
  have same := Option.some.inj (found.symm.trans atArm)
  subst a
  have eq : roots = established := adds.established
  subst roots
  obtain ⟨e, mem, dst, call, exit⟩ := test_edge (fn := fn) (pt := pt) (stmt := stmt) (k := k)
    (established := established) (target := testEdge fn.body pos stmt (followingWith fn.body pos) k)
    (acts := acts) (c := { info, after := steps, applies := dc.applies }) stays quiet chosen
  refine ⟨info, pats, arm, steps, hold, drop, zs, typed, patterns, atArm, adds, e, ?_, dst, call, exit⟩
  rw [table]
  exact List.mem_flatMap.2 ⟨((steps, established), k), List.mk_mem_zipIdx_iff_getElem?.2 at_, mem⟩

/-- The actual selection supplies the arm fact, including the negative
facts for the earlier patterns when the default arm is taken. -/
theorem selected_after_call {R : Reader} {source : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {st : State (R.setting source)} {a : ArrivalAt (R.setting source)} {inputs : SValuation → Prop}
    {v site : String} {pats : List ArmPattern} {k : Nat} {w : Owned} {ty : (R.setting source).Ty}
    (along : AlongFrom R source m prior s f st inputs (some a) [] a inputs)
    (wf : st.WellFormed = true) (isVal : st.isVal (st.canon v) = true)
    (typed : st.tyOf (st.canon v) = some ty)
    (value : ∀ u, inputs u → CoversUnder (R.setting source) st a u →
      contentIn (evalAll (R.setting source) u st) (st.canon v) = some (.owned w))
    (patterns : (armsOf stmt).mapM (patternOf (R.params source) (R.source source)) = some pats)
    (fits : SelectsArm (R.setting source) (R.params source) (R.source source) (armsOf stmt) ty w)
    (selected : selectArm (R.params source) (R.source source) (armsOf stmt) w = .ok k) :
    AlongFrom R source m prior s f st inputs (some a) [.arm v pats k site] a
      (FromAct st (.arm v pats k site) a a inputs) := by
  obtain ⟨_, _, _, pattern, _, says, before, _⟩ := selected_says patterns fits selected
  have taken := taken_selected (site := site) wf pattern isVal typed value says before
  exact along.step taken fun _ => rfl

end Kernel.DescribeProof.InPlaceCalls
