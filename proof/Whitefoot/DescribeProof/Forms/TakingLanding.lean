module

public import Whitefoot.DescribeProof.Forms.Coded
public import Whitefoot.DescribeProof.Forms.Landing
public import Whitefoot.DescribeProof.RootTypes.Arrive
public import Whitefoot.DescribeProof.RootTypes.Restored
public import Whitefoot.DescribeProof.RootTypes.Backed
public import Whitefoot.DescribeProof.RootTypes.RowStatement
public import Whitefoot.DescribeProof.RootTypes.Wants

/-!
# Where the edges of the taking group go (part L8, #2122)

An edge with no call that a statement of this group has past its first row goes
to another statement, to the phase that takes an edge of a test, to a counted
loop's header, or, from the row that releases a call statement's results, to
the statement's own end (`later_lands`). No row there begins by taking what an
earlier row kept, and none of these statements returns, so no hidden slot is
listed there (`taking_slots`). Nor is one at the second row of a part move
(`second_slots`), which reads the values the first row holds by their names.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.SiteTargets DescribeProof.FirstReads

/-! ## The points -/

/-- Where an edge with no call of a statement of the taking group goes. -/
def TakeLands (fn : SourceFn) (pos : SPos) (p : SPos × Nat) : Prop :=
  Came fn.body p ∨ (p.1 = pos ∧ (leavePhase 0 ≤ p.2 ∨ p.2 = 12)) ∨
    (p.1 = pos ∧ p.2 = 2 ∧ prodAt fn.body pos = some "for_stmt") ∨
    (p.1 = pos ∧ p.2 = 1 ∧ prodAt fn.body pos = some "expr_stmt")

section Lands

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s : Tree} {rd : ActReads σ} {fuel : Nat}

/-- The edge goes to such a point of the same function. -/
def TakeLanded (fn : SourceFn) (pt : SourcePt) (e : SymEdge σ) : Prop :=
  e.dst.fn = pt.fn ∧ e.dst.caller = none ∧ TakeLands fn pt.pos (e.dst.pos, e.dst.phase)

/-- Each place an edge may be asked to go to is such a point. -/
def Goes (fn : SourceFn) (pos : SPos) (q : Option Arrival) : Prop := ∀ a, q = some a → TakeLands fn pos a.1

private theorem goes_none {pos : SPos} : Goes fn pos none := fun _ h => by cases h

private theorem goes_following {pos q : SPos} : Goes fn pos (followingWith fn.body q) :=
  fun _ h => .inl (following_came h)

private theorem goes_enter {pos q : SPos} {k : Nat} : Goes fn pos (enterWith fn.body q k) :=
  fun _ h => .inl (enter_came h)

private theorem goes_bind {α : Type} {pos : SPos} {o : Option α} {g : α → Option Arrival}
    (h : ∀ x, Goes fn pos (g x)) : Goes fn pos (o.bind g) := fun a e => by
  obtain ⟨x, _, e⟩ := Option.bind_eq_some_iff.1 e
  exact h x a e

private theorem goes_through {pos : SPos} {phase : Nat} {a : Arrival} (h : TakeLands fn pos a.1) :
    TakeLands fn pos (throughCompletion fn.body pos phase a).1 := by
  unfold throughCompletion
  split
  · exact .inr (.inl ⟨rfl, .inr rfl⟩)
  · exact h

/-- An edge of a test goes on its way or to the phase that takes it. -/
theorem goes_test {established : List String} {k : Nat} {a : Arrival}
    (h : testTarget posInfo fn pt.pos pt.phase established s k
      (testEdge fn.body pt.pos s (followingWith fn.body pt.pos) k) = some a) : TakeLands fn pt.pos a.1 := by
  unfold testTarget at h
  obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.1 h
  have goes : TakeLands fn pt.pos t.1 := by
    rcases test_goes found with h | ⟨i, h⟩
    · exact .inl (following_came h)
    · exact .inl (enter_came h)
  dsimp only at eq
  split at eq
  · subst eq
    exact goes_through goes
  · subst eq
    refine .inr (.inl ⟨rfl, .inl ?_⟩)
    show 20 + 0 ≤ 20 + k
    omega

/-- Each edge `mkEdge` makes goes where it is asked to, or to the completion of
the atomic statement it leaves. -/
theorem mk_takes {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {owns : List (String × String)} (goes : ∀ a, q = some a → TakeLands fn pt.pos a.1) :
    ∀ e ∈ mkEdge fn pt established k q acts none owns, TakeLanded fn pt e := by
  intro e he
  unfold mkEdge at he
  obtain ⟨t, mem, made⟩ := List.mem_map.1 he
  obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 (Option.mem_toList.1 mem))
  have lands := goes_through (phase := pt.phase) (goes a rfl)
  revert made lands
  generalize throughCompletion fn.body pt.pos pt.phase a = t
  obtain ⟨⟨pos, phase⟩, passed⟩ := t
  intro made lands
  subst made
  exact ⟨rfl, rfl, lands⟩

private theorem all_append {P : SymEdge σ → Prop} {xs ys : List (SymEdge σ)} (h : ∀ e ∈ xs, P e) (h' : ∀ e ∈ ys, P e) :
    ∀ e ∈ xs ++ ys, P e := fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

/-- A kind that is no test's is the statement's own. -/
private theorem own_kind {d : String} (h : (testKind? s).getD s.prod = d) (noIf : d ≠ "if_stmt")
    (noMatch : d ≠ "match_stmt") : s.prod = d := by
  cases kind : testKind? s with
  | none => rwa [kind, Option.getD_none] at h
  | some t =>
    rw [kind, Option.getD_some] at h
    rcases testKind_cases kind with e | e
    · exact (noIf (h.symm.trans e)).elim
    · exact (noMatch (h.symm.trans e)).elim

/-- The phases of this group past a statement's first row, but for the second
row of a part move. -/
def Resuming (phase : Nat) : Prop :=
  phase = 1 ∨ phase = 2 ∨ phase = 3 ∨ phase = 10 ∨ phase = 18 ∨ phase = 19

set_option maxHeartbeats 2000000 in
/-- Each edge of a statement past its first row has no call and goes to such a
point. -/
theorem later_lands (prod : prodAt fn.body pt.pos = some s.prod) (ret : s.prod ≠ "return_stmt")
    (passed : propagated? s = none) (later : Resuming pt.phase) :
    ∀ e ∈ stmtEdges prm sp src fn pt s rd fuel, TakeLanded fn pt e := by
  unfold Resuming at later
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNext : Goes fn pt.pos next := goes_following
  have hEdge : ∀ (k : Nat) q acts owns, Goes fn pt.pos q → ∀ e ∈ edge k q acts none owns, TakeLanded fn pt e :=
    fun _ _ _ _ h => mk_takes h
  have hOnEdge : ∀ est (k : Nat), Goes fn pt.pos (onEdge est k) := fun est k a h => goes_test h
  have hBranches : ∀ acts c, ∀ e ∈ branches acts c, TakeLanded fn pt e := by
    intro acts c
    exact all_append (hEdge _ _ _ _ (hOnEdge _ _)) (hEdge _ _ _ _ (hOnEdge _ _))
  have hArms : ∀ acts after v m, ∀ e ∈ armEdges acts after v m, TakeLanded fn pt e := by
    intro acts after v m e he
    simp only [armEdges] at he
    obtain ⟨x, _, he⟩ := List.mem_flatMap.1 he
    exact mk_takes (hOnEdge _ _) e he
  have hResume : s.prod = "expr_stmt" → Goes fn pt.pos resume := by
    intro kind a h
    obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold stmtContinuation
    split
    · exact hNext b found
    · exact .inr (.inr (.inr ⟨rfl, rfl, prod.trans (congrArg some kind)⟩))
  have hHeader : s.prod = "for_stmt" → Goes fn pt.pos (some ((pt.pos, 2), [.header pt.pos])) := by
    intro kind a h
    cases h
    exact .inr (.inr (.inl ⟨rfl, rfl, prod.trans (congrArg some kind)⟩))
  have hPassed : (propagated? s).isSome = true → False := fun h => by
    rw [passed] at h
    cases h
  have hNil : ∀ e ∈ ([] : List (SymEdge σ)), TakeLanded fn pt e := fun _ h => by cases h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone resume
  have early : ¬ leavePhase 0 ≤ pt.phase := by
    unfold leavePhase
    omega
  rw [ite_eq_right early]
  clear early
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase at later
  split
  all_goals first
    | (exfalso; omega)
    | exact hNil
    | exact (ret (own_kind (by first | assumption | (subst_vars; assumption)) (by decide) (by decide))).elim
    | with_reducible repeat' first
        | exact hNil
        | exact hBranches _ _
        | exact hArms _ _ _ _
        | exact (hPassed (by assumption)).elim
        | (refine all_append ?_ ?_)
        | (refine hEdge _ _ _ _ ?_)
        | exact hNext
        | exact hOnEdge _ _
        | exact goes_enter
        | exact goes_none
        | exact goes_following
        | exact hResume (own_kind (by first | assumption | (subst_vars; assumption)) (by decide) (by decide))
        | exact hHeader (own_kind (by first | assumption | (subst_vars; assumption)) (by decide) (by decide))
        | exact goes_bind fun _ => goes_following
        | split
        | (dsimp only)

set_option maxHeartbeats 2000000 in
/-- Past phase 1 only a counted loop and a call statement have edges. -/
theorem later_kind {e : SymEdge σ} (he : e ∈ stmtEdges prm sp src fn pt s rd fuel) (later : Resuming pt.phase)
    (one : pt.phase ≠ 1) : s.prod = "for_stmt" ∨ s.prod = "expr_stmt" := by
  refine Classical.byContradiction fun other => ?_
  have noFor : s.prod ≠ "for_stmt" := fun h => other (.inl h)
  have noExpr : s.prod ≠ "expr_stmt" := fun h => other (.inr h)
  unfold Resuming at later
  have early : ¬ leavePhase 0 ≤ pt.phase := by
    unfold leavePhase
    omega
  unfold stmtEdges at he
  extract_lets at he
  rw [ite_eq_right early] at he
  clear early
  revert he
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase at later one
  split
  all_goals first
    | (exfalso; omega)
    | exact (noFor (own_kind (by first | assumption | (subst_vars; assumption)) (by decide) (by decide))).elim
    | exact (noExpr (own_kind (by first | assumption | (subst_vars; assumption)) (by decide) (by decide))).elim
    | (intro he; cases he)

/-- Each edge with no call of the first row of a test, of a counted loop or of a
`let` that takes a place apart goes to such a point. -/
theorem first_lands (prod : prodAt fn.body pt.pos = some s.prod) (zero : pt.phase = 0)
    (kind : ((testKind? s).getD s.prod = "match_stmt" ∨ (testKind? s).getD s.prod = "if_stmt") ∨
      (testKind? s = none ∧ s.prod = "for_stmt") ∨
      (testKind? s = none ∧ s.prod = "let_stmt" ∧ formOf s = some ("let_stmt", "destructure") ∧
        ∃ p, s.kids.find? (·.prod == "place") = some p)) :
    ∀ e ∈ stmtEdges prm sp src fn pt s rd fuel, e.call = none → TakeLanded fn pt e := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNext : Goes fn pt.pos next := goes_following
  have hEdge : ∀ (k : Nat) q acts owns, Goes fn pt.pos q →
      ∀ e ∈ edge k q acts none owns, e.call = none → TakeLanded fn pt e :=
    fun _ _ _ _ h e mem _ => mk_takes h e mem
  have hBranches : ∀ acts c, ∀ e ∈ branches acts c, e.call = none → TakeLanded fn pt e := by
    intro acts c
    exact all_append (hEdge _ _ _ _ fun a h => goes_test h) (hEdge _ _ _ _ fun a h => goes_test h)
  have hArms : ∀ acts after v m, ∀ e ∈ armEdges acts after v m, e.call = none → TakeLanded fn pt e := by
    intro acts after v m e he _
    simp only [armEdges] at he
    obtain ⟨x, _, he⟩ := List.mem_flatMap.1 he
    exact mk_takes (fun a h => goes_test h) e he
  have hWith : ∀ est k q dc after, ∀ e ∈ callEdgeWith est k q dc after, e.call = none → TakeLanded fn pt e := by
    intro est k q dc after e mem none_
    simp only [callEdgeWith] at mem
    split at mem
    · unfold mkEdge at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      cases none_
    · cases mem
  have hCall : ∀ k q dc after, ∀ e ∈ callEdge k q dc after, e.call = none → TakeLanded fn pt e :=
    fun k q dc after => hWith [] k q dc after
  have hHeader : s.prod = "for_stmt" → Goes fn pt.pos (some ((pt.pos, 2), [.header pt.pos])) := by
    intro kind a h
    cases h
    exact .inr (.inr (.inl ⟨rfl, rfl, prod.trans (congrArg some kind)⟩))
  have hNil : ∀ e ∈ ([] : List (SymEdge σ)), e.call = none → TakeLanded fn pt e := fun _ h => by cases h
  rcases kind with (kind | kind) | ⟨test, kind⟩ | ⟨test, kind, shape, p, found⟩
  · clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
      startEdge edge apart site listed discarding alone resume
    simp only [zero, early0, kind, ↓reduceIte]
    split
    · split
      · split
        · exact hCall _ _ _ _
        · intro e he
          obtain ⟨⟨⟨_, _⟩, _⟩, _, he⟩ := List.mem_flatMap.1 he
          exact hWith _ _ _ _ _ e he
      · split
        · exact hArms _ _ _ _
        · exact hNil
    · exact hNil
  · clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
      startEdge edge apart site listed discarding alone resume
    simp only [zero, early0, kind, ↓reduceIte]
    split
    · split
      · split
        · exact hCall _ _ _ _
        · exact all_append (hCall _ _ _ _) (hCall _ _ _ _)
      · split
        · exact hBranches _ _
        · exact hNil
    · exact hNil
  · clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
      startEdge edge apart site listed discarding alone resume
    simp only [zero, early0, test, kind, Option.getD_none, ↓reduceIte]
    split
    · split
      · split
        · exact hEdge _ _ _ _ (hHeader kind)
        · exact hNil
      · exact hNil
    · exact hNil
  · have whole : ∃ es, apart = some es ∧ ∀ e ∈ es, e.call = none → TakeLanded fn pt e := by
      simp only [apart, shape, found]
      refine ⟨_, rfl, ?_⟩
      clear_value edge
      repeat' first
        | exact hEdge _ _ _ _ hNext
        | exact hNil
        | split
    obtain ⟨es, eq, lands⟩ := whole
    clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
      startEdge edge apart site listed discarding alone resume
    subst eq
    simp only [zero, early0, test, kind, Option.getD_none, ↓reduceIte]
    exact lands

end Lands

/-! ## The statement past a part move -/

section Rows

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {pos : SPos} {s0 : Tree}

private theorem propagation_parent :
    ∀ p ∈ grammar, "propagate_let_rhs" ∈ DeliveryProof.refsE p.rhs → p.name = "let_stmt" := by
  decide +kernel

private theorem parent_let {t : Tree} (derived : RootTypes.Derived t)
    {ks : List Tree} (mem : .node "propagate_let_rhs" ks ∈ t.kids) : t.prod = "let_stmt" := by
  cases t with
  | leaf tok => cases mem
  | node p kids =>
    obtain ⟨pr, hp, shape⟩ := derived
    obtain ⟨inside, named⟩ := DeliveryProof.production_mem hp
    exact named.symm.trans (propagation_parent pr inside (DeliveryProof.kid_ref shape mem))

open RootTypes in
/-- Only a `let` propagates a failure, over held operands too [GRAM-4]. -/
theorem row_unpropagated (reads : R.Reads src) (hf : fn ∈ (R.source src).fns)
    (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod ≠ "let_stmt") :
    propagated? (RootTypes.rowStmt fn pos s0) = none := by
  refine Option.not_isSome_iff_eq_none.1 fun some_ => kind ?_
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 some_
  obtain ⟨rhs, found, _⟩ := Option.bind_eq_some_iff.1 he
  have mem := List.mem_of_find?_eq_some found
  have prod := found_prod found
  have tree := stmt_derived reads hf stands
  obtain ⟨ks, rfl⟩ := node_of prod (by decide)
  cases move : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    rw [rowStmt_none move] at mem
    exact parent_let tree.self mem
  | some m =>
    rw [rowStmt_some move] at mem
    have root := root_of tree
    obtain ⟨_, same, whole⟩ := restored move (fun e he => row_written root he)
      (tree.imp fun _ h => h.fit) tree.self (fun eq => absurd eq kind)
    obtain ⟨a, ha, _⟩ := partMove_moves move
    have other : m.stmt.prod ≠ "atom" ∧ m.stmt.prod ≠ "callee" := by
      rw [same]
      constructor <;> intro kind <;>
      · unfold rowExprs at ha
        rw [kind] at ha
        have ha : a ∈ ([] : List Tree) := ha
        cases ha
    have back : m.written (.node "propagate_let_rhs" ks) ∈ m.stmt.kids.map m.written :=
      List.mem_map_of_mem mem
    rw [← kids_back other.1 other.2, whole, written_node (by decide) (by decide)] at back
    exact parent_let tree.self back

/-- A statement whose rows neither return nor propagate records no end of its
function's activation. -/
theorem row_exits (reads : R.Reads src) (hf : fn ∈ (R.source src).fns) (stands : stmtAt fn.body pos = some s0)
    (ret : s0.stmt.prod ≠ "return_stmt") (passed : propagated? (RootTypes.rowStmt fn pos s0) = none) :
    (R.symbolic src).exits.filter (fun x => x.point.fn == fn.name && x.point.pos == pos) = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx same => ?_
  obtain ⟨sameFn, samePos⟩ := Bool.and_eq_true_iff.1 same
  obtain ⟨e, he, atPos, ends⟩ := ending_at reads hf hx (beq_iff_eq.1 sameFn)
  have here := atPos.trans (beq_iff_eq.1 samePos)
  have listed : listStage? (R.params src) (R.source src) fn.name s0.stmt e.src.phase = none := by
    simp [listStage_eq, ret]
  have raw : statementMove? (R.params src) (R.source src) fn.name (scopeAt fn pos) s0.stmt =
      partMove? (scopeAt fn pos) s0.stmt := by simp [statementMove?, stagedList?, ret]
  cases moved : partMove? (scopeAt fn pos) s0.stmt with
  | none =>
    rw [RootTypes.rowStmt_none moved] at passed
    simp only [symEdgesOf, here, stands, listed, raw, moved] at he
    rw [stmtEdges_continue _ _ _ _ _ ret passed e he] at ends
    cases ends
  | some pm =>
    rw [RootTypes.rowStmt_some moved] at passed
    have ret' : pm.stmt.prod ≠ "return_stmt" := by
      rw [partMove_prod moved]
      exact ret
    simp only [symEdgesOf, here, stands, listed, raw, moved] at he
    split at he
    · split at he
      · have noExit : e.exit = none := congrArg SymEdge.exit (List.mem_singleton.1 he)
        rw [noExit] at ends
        cases ends
      · cases he
    · split at he
      · have impossible : (none : Option SymExit) = some ⟨x.value, x.info⟩ := by
          refine continues_map _ (fun e1 => ?_) ?_ e he _ ends
          · split <;> rfl
          · intro e1 mem x1 exit
            exact (stmtEdges_continue _ _ _ _ _ ret' passed e1 mem).symm.trans exit
        cases impossible
      · rw [stmtEdges_continue _ _ _ _ _ ret' passed e he] at ends
        cases ends

end Rows

/-! ## What is kept there -/

section Slots

variable {R : Reader} {src : SourceProgram} {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

private theorem info_prod {d : SourcePt} {p : String} (at_ : prodAt fn.body d.pos = some p) {pi : PosInfo}
    (info : posInfo fn d.pos = some pi) : pi.stmt.prod = p := by
  obtain ⟨s1, here, eq⟩ := Option.map_eq_some_iff.1 info
  unfold prodAt at at_
  rw [here] at at_
  rw [← eq]
  exact Option.some.inj at_

/-- No hidden slot is listed where an edge of a statement of this group goes. -/
theorem taking_slots (names : SourceNames.Fns (R.source src)) (reads : R.Reads src) (hf : fn ∈ (R.source src).fns)
    (fn_ : (R.source src).fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (ret : s0.stmt.prod ≠ "return_stmt") (passed : propagated? (RootTypes.rowStmt fn pt.pos s0) = none)
    {e : SymEdge (R.setting src)} (landed : TakeLanded fn pt e) (act : ActId) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) e.dst act) e.dst act = [] := by
  obtain ⟨sameFn, plain, lands⟩ := landed
  have fn' : (R.source src).fn? e.dst.fn = some fn := by rw [sameFn]; exact fn_
  have unhashed : ∀ g ∈ (R.source src).fns, FnNamesOf Unhashed g := fun g hg => reads_unhashed reads hg
  rcases lands with came | ⟨here, late⟩ | ⟨here, two, kind⟩ | ⟨here, one, kind⟩
  · have phases : e.dst.phase ≠ 2 ∧ e.dst.phase ≠ runLeavePhase ∧ e.dst.phase ≠ loopLaunchPhase := by
      unfold runLeavePhase loopLaunchPhase
      rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only at h <;> omega
    refine SitePlaces.no_slots ?_ (row_begins reads plain phases.1 phases.2.1 phases.2.2
      (fresh_begins unhashed plain (came_fresh fn' came) act))
    rcases came with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> dsimp only at h <;> omega
  · have here : e.dst.pos = pt.pos := here
    have late : leavePhase 0 ≤ e.dst.phase ∨ e.dst.phase = 12 := late
    have phases : e.dst.phase ≠ 2 ∧ e.dst.phase ≠ runLeavePhase ∧ e.dst.phase ≠ loopLaunchPhase := by
      unfold runLeavePhase loopLaunchPhase
      unfold leavePhase at late
      omega
    have begins := row_begins reads plain phases.1 phases.2.1 phases.2.2 (act := act) (later_begins plain late (by
      intro g pi found info
      obtain rfl : fn = g := Option.some.inj (fn'.symm.trans found)
      obtain ⟨s1, at_, eq⟩ := Option.map_eq_some_iff.1 info
      rw [here, stands] at at_
      cases at_
      have is : pi.stmt = s0.stmt := by rw [← eq]
      simp [listStage_eq, is, ret]) act)
    have named : e.dst.fn = fn.name := (by simpa using List.find?_some fn' : fn.name = e.dst.fn).symm
    revert begins
    generalize Code.rowAt (R.code src) e.dst act = row
    intro begins
    unfold hiddenSlots
    dsimp only
    refine List.append_eq_nil_iff.mpr ⟨List.append_eq_nil_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)
    · split
      · simp only [named, here, row_exits reads hf stands ret passed, List.flatMap_nil]
      · rfl
    · rw [fn', Option.bind_some, here, stands]
      dsimp only [Option.map_some]
      exact ite_eq_right (by simpa using ret)
  · have here : e.dst.pos = pt.pos := here
    have two : e.dst.phase = 2 := two
    have fresh : ∀ g pi, (R.source src).fn? e.dst.fn = some g → posInfo g e.dst.pos = some pi →
        Fresh e.dst.phase pi := by
      intro g pi found info
      obtain rfl : fn = g := Option.some.inj (fn'.symm.trans found)
      exact .inr (.inr (.inr (.inr (.inr ⟨.inl two, info_prod (by rw [here]; exact kind) info⟩))))
    refine SitePlaces.no_slots (.inl (by omega)) ?_
    show FirstReads.Begins _ ((R.code src).rowAt e.dst act)
    unfold SiteCode.rowAt
    split
    · exact launch_begins unhashed _ _ _
    · rw [plain]
      show FirstReads.Begins _ ((R.code src).plainRow e.dst act)
      have leave : (e.dst.phase == runLeavePhase) = false := beq_eq_false_iff_ne.2 (by unfold runLeavePhase; omega)
      have resume : (e.dst.phase == loopLaunchPhase) = false := by rw [two]; rfl
      unfold SiteCode.plainRow
      split
      · exact fresh_begins unhashed plain fresh _
      · rename_i k found
        split
        · unfold loopHeaderRow
          split
          · exact True.intro
          · rename_i pi info
            exact counter_apart (pt := e.dst) (unhashed k (List.mem_of_find?_eq_some found)) info act
        · simp only [leave, resume, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact fresh_begins unhashed plain fresh _
  · have here : e.dst.pos = pt.pos := here
    have one : e.dst.phase = 1 := one
    refine SitePlaces.no_slots (.inl (by omega)) (row_begins reads plain (by omega) (by unfold runLeavePhase; omega) (by unfold loopLaunchPhase; omega)
      (second_begins names plain (fun g pi found info => .inr ?_) act))
    obtain rfl : fn = g := Option.some.inj (fn'.symm.trans found)
    have is := info_prod (by rw [here]; exact kind) info
    exact ⟨one, is, fun m moves => (partMove_prod moves).trans is⟩

/-- Nor is one listed at the second row of a statement that moves a part. -/
theorem second_slots (names : SourceNames.Fns (R.source src)) (reads : R.Reads src)
    (fn_ : (R.source src).fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0) (plain : pt.caller = none)
    (ordinary : listStage? (R.params src) (R.source src) pt.fn s0.stmt 0 = none)
    {pm : PartMove} (moves : partMove? (scopeAt fn pt.pos) s0.stmt = some pm) (second : pt.phase = afterPartMove)
    (act : ActId) :
    hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) pt act) pt act = [] := by
  have eleven : pt.phase = 11 := second
  refine SitePlaces.no_slots_kept (.inr (.inr (.inr (.inl eleven)))) (row_begins reads plain (by omega) (by unfold runLeavePhase; omega) (by unfold loopLaunchPhase; omega)
    (second_begins names plain (fun g pi found info => .inl ⟨second, pm, ?_⟩) act))
  obtain rfl : fn = g := Option.some.inj (fn_.symm.trans found)
  obtain ⟨pi', info', stmt, scope, _⟩ := position_info stands
  obtain rfl : pi' = pi := Option.some.inj (info'.symm.trans info)
  rw [stmt, scope]
  unfold listStage? at ordinary
  cases staged : stagedList? (R.params src) (R.source src) pt.fn s0.stmt with
  | none => simp [statementMove?, staged, moves]
  | some es => simp [staged] at ordinary

end Slots

end FormsProof

end Kernel
