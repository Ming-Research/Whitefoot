import Whitefoot.DescribeProof.Forms.AsideParts
import Whitefoot.DescribeProof.Forms.Selection
import Whitefoot.DescribeProof.InPlaceTest

/-!
# The selected arm of an operation used as a scrutinee

The argument acts belong to the call. The arm fact, payload reads and
declarations belong to its continuation. Use the arm table from #2122
without assuming that evaluation of the scrutinee has no declared call.
-/

namespace Kernel.FormsProof

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}

/-- What the edge of the arm `a`, the `k`th, adds after the acts of the
scrutinee, and the roots it establishes. -/
def armStep (s : Tree) (pos : SPos) (nm : String → String) (after : List (Act σ)) (v : String)
    (m : Option (Matched σ)) (pats : List ArmPattern) (x : Tree × Nat) : Option (List (Act σ) × List String) :=
  match m, armBinders x.1 with
  | none, _ :: _ => none
  | none, [] => some (.arm v pats x.2 (nm s!"arm {x.2}") :: after, [])
  | some m, _ => (bindPayloads m (fun tag => nm s!"arm {x.2} {tag}") (pos ++ [x.2]) x.1 after).map fun binds =>
    (.arm v pats x.2 (nm s!"arm {x.2}") :: binds, (boundIn s x.2 (pos ++ [x.2])).map (·.2))

/-- What each arm's edge adds once the scrutinee's value `v` is in the state,
with the roots it establishes, as `stmtEdges` makes them. -/
def armedSteps (prm : RowParams) (src : Source) (s : Tree) (pos : SPos) (nm : String → String) (after : List (Act σ))
    (v : String) (m : Option (Matched σ)) : List (List (Act σ) × List String) :=
  (((armsOf s).mapM (patternOf prm src)).bind fun pats =>
    (armsOf s).zipIdx.mapM (armStep s pos nm after v m pats)).getD []

/-- An entry of an arm: the field and its binder, with the act that takes the
payload and the declaration of the binder. -/
def BindsPayload (m : Matched σ) (nm : String → String) (blk : SPos) (variant : String)
    (z : (String × String) × Act σ × Act σ) : Prop :=
  m.payload (nm s!"payload {z.1.2}") variant z.1.1 = some z.2.1 ∧
    z.2.2 = .declare z.1.2 (binderName z.1.2 blk) (nm s!"payload {z.1.2}") (nm s!"version {z.1.2}")

/-- What the edge of the arm `a`, the `k`th, adds, and the roots it
establishes. -/
structure ArmAdds (s : Tree) (pos : SPos) (nm : String → String) (after : List (Act σ)) (v : String)
    (m : Option (Matched σ)) (pats : List ArmPattern) (a : Tree) (k : Nat) (hold drop : List (Act σ))
    (zs : List ((String × String) × Act σ × Act σ)) (x : List (Act σ) × List String) : Prop where
  steps : x.1 = .arm v pats k (nm s!"arm {k}") :: (hold ++ zs.map (·.2.1) ++ after ++ zs.map (·.2.2) ++ drop)
  binders : armBinders a = zs.map Prod.fst
  established : x.2 = (boundIn s k (pos ++ [k])).map (·.2)
  bare : zs = [] → hold = [] ∧ drop = []
  binds : zs ≠ [] → ∃ (m' : Matched σ) (t : Tok) (rest : List Tree), m = some m' ∧ a.kids = .leaf t :: rest ∧
    hold = m'.hold ∧ drop = m'.drop ∧
      ∀ z ∈ zs, BindsPayload m' (fun tag => nm s!"arm {k} {tag}") (pos ++ [k]) t.text z

theorem boundIn_bare {s a : Tree} {k : Nat} {blk : SPos} (self : s.stmt = s) (loops : s.prod ≠ "for_stmt")
    (holds : s.prod ≠ "atomic_stmt") (at_ : (armsOf s)[k]? = some a) (none_ : armBinders a = []) :
    boundIn s k blk = [] := by
  unfold boundIn bindsIn
  dsimp only
  rw [self, ite_eq_right (fun is => loops (eq_of_beq is)), ite_eq_right (fun is => holds (eq_of_beq is)), at_]
  simp [none_]

/-- An arm with a pattern begins with the pattern's token. -/
theorem pattern_kids {a : Tree} {p : ArmPattern} (pattern : patternOf prm src a = some p) :
    ∃ t rest, a.kids = .leaf t :: rest := by
  unfold patternOf at pattern
  split at pattern
  · next t rest kids => exact ⟨t, rest, kids⟩
  · cases pattern

/-- The payloads an arm binds, read and declared around the acts `after`. -/
theorem bound_payloads {m : Matched σ} {nm : String → String} {blk : SPos} {a : Tree} {after binds : List (Act σ)}
    {p : ArmPattern} (pattern : patternOf prm src a = some p) (made : bindPayloads m nm blk a after = some binds) :
    ∃ hold drop zs, binds = hold ++ zs.map (·.2.1) ++ after ++ zs.map (·.2.2) ++ drop ∧
      armBinders a = zs.map Prod.fst ∧ (zs = [] → hold = [] ∧ drop = []) ∧
      (zs ≠ [] → ∃ (t : Tok) (rest : List Tree), a.kids = .leaf t :: rest ∧ hold = m.hold ∧ drop = m.drop ∧
        ∀ z ∈ zs, BindsPayload m nm blk t.text z) := by
  obtain ⟨t, rest, kids⟩ := pattern_kids pattern
  cases bound : armBinders a with
  | nil =>
    unfold bindPayloads at made
    rw [kids, bound] at made
    have made : some after = some binds := made
    cases made
    exact ⟨[], [], [], by simp, rfl, fun _ => ⟨rfl, rfl⟩, fun ne => absurd rfl ne⟩
  | cons b bs =>
    unfold bindPayloads at made
    rw [kids, bound] at made
    obtain ⟨takes, all_, made⟩ := Option.bind_eq_some_iff.1 made
    have made : some (m.hold ++ takes.map (·.1) ++ after ++ takes.map (·.2) ++ m.drop) = some binds := made
    cases made
    obtain ⟨zs, fields, rfl, each⟩ := mapM_zip all_
    refine ⟨m.hold, m.drop, zs, by rw [List.map_map, List.map_map]; rfl, fields, fun nil => ?_, fun _ =>
      ⟨t, rest, kids, rfl, rfl, fun z mem => ?_⟩⟩
    · rw [nil] at fields
      cases fields
    · obtain ⟨⟨g, x⟩, act, decl⟩ := z
      obtain ⟨take, pay, eq⟩ := Option.bind_eq_some_iff.1 (each _ mem)
      have eq := Prod.mk.inj (Option.some.inj eq)
      exact ⟨pay.trans (congrArg some eq.1), eq.2.symm⟩

/-- Each edge of a match is an arm's, and each arm has one. -/
theorem armed_at {s : Tree} {pos : SPos} {nm : String → String} {after : List (Act σ)} {v : String}
    {m : Option (Matched σ)} (self : s.stmt = s) (loops : s.prod ≠ "for_stmt") (holds : s.prod ≠ "atomic_stmt")
    (some_ : armedSteps prm src s pos nm after v m ≠ []) :
    ∃ pats, (armsOf s).mapM (patternOf prm src) = some pats ∧
      (∀ (k : Nat) (a : Tree), (armsOf s)[k]? = some a → ∃ x, (armedSteps prm src s pos nm after v m)[k]? = some x) ∧
      ∀ (k : Nat) (x : _), (armedSteps prm src s pos nm after v m)[k]? = some x → ∃ (a : Tree), ∃ hold drop zs,
        (armsOf s)[k]? = some a ∧ ArmAdds s pos nm after v m pats a k hold drop zs x := by
  generalize is : armedSteps prm src s pos nm after v m = l at some_ ⊢
  unfold armedSteps at is
  cases patterns : (armsOf s).mapM (patternOf prm src) with
  | none =>
    rw [patterns] at is
    exact absurd is.symm some_
  | some pats =>
    rw [patterns, Option.bind_some] at is
    cases all_ : (armsOf s).zipIdx.mapM (armStep s pos nm after v m pats) with
    | none =>
      rw [all_] at is
      exact absurd is.symm some_
    | some l' =>
      rw [all_, Option.getD_some] at is
      subst is
      have index : ∀ k : Nat, (armsOf s).zipIdx[k]? = ((armsOf s)[k]?).map fun a => (a, k) := by simp
      refine ⟨pats, rfl, fun k a at_ => ?_, fun k x at_ => ?_⟩
      · obtain ⟨y, there, _⟩ := (mapM_at all_ k).1 (a, k) (by rw [index, at_]; rfl)
        exact ⟨y, there⟩
      · obtain ⟨⟨a, k'⟩, there, gives⟩ := (mapM_at all_ k).2 x at_
        rw [index] at there
        obtain ⟨a', found, eq⟩ := Option.map_eq_some_iff.1 there
        cases eq
        obtain ⟨p, _, pattern⟩ := (mapM_at patterns k).1 a found
        unfold armStep at gives
        cases m with
        | none =>
          cases bound : armBinders a with
          | cons _ _ =>
            simp only [bound] at gives
            cases gives
          | nil =>
            simp only [bound, Option.some.injEq] at gives
            subst gives
            refine ⟨a, [], [], [], found, ⟨by simp, bound, ?_, fun _ => ⟨rfl, rfl⟩, fun ne => absurd rfl ne⟩⟩
            rw [boundIn_bare self loops holds found bound]
            rfl
        | some m' =>
          obtain ⟨binds, made, eq⟩ := Option.map_eq_some_iff.1 gives
          subst eq
          obtain ⟨hold, drop, zs, eq, bound, bare, each⟩ := bound_payloads pattern made
          subst eq
          refine ⟨a, hold, drop, zs, found, ⟨rfl, bound, rfl, bare, fun ne => ?_⟩⟩
          obtain ⟨t, rest, kids, h, d, each⟩ := each ne
          exact ⟨m', t, rest, rfl, kids, h, d, each⟩


end Kernel.FormsProof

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
