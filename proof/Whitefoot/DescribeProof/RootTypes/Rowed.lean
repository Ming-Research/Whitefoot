module

public import Whitefoot.DescribeProof.RootTypes.Edged
public import Whitefoot.DescribeProof.RootTypes.Slots
public import Whitefoot.DescribeProof.RootTypes.Taken
public import Whitefoot.DescribeProof.RootTypes.RowStatement

/-!
# Each edge of a point's row gives its roots their types (#2031)

The row of a point is its statement's, a stage of a result list, or one of a
part move's two (`symEdgesOf`). Each of its edges gives roots the types the
point wants and leaves the slots that go with it (`row_good`). A part move's
first row hands its slots to the second (`slots_carried`), a call's result is
there where phase 1 takes it (`takes_back`), and a counted loop's preheader
binds the loop's binder (`binder_bound`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (partMove_prod prodAt not_loop stays_here testKind_cases)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {m : PartMove} {pos : SPos} {pt : SourcePt} {s s0 : Tree}
  {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} {phase : Nat} {st : State σ}

/-! ## The statement a row carries out -/

/-- What a point's state has beside the types of its roots: at the second row
of a part move the parts it moves are places, and at phase 1 the result the
statement takes is there. -/
structure Reached (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat)
    (st : State σ) : Prop where
  parts : leavingSlots prm src f pos phase = true → ∀ m ∈ heldMoves prm src f pos phase, MovesParts σ prm src f pos m
  result : phase = 1 → ∀ s0, stmtAt f.body pos = some s0 → Taking (rowStmt f pos s0) →
    Returned prm sp src f.name (rowStmt f pos s0) pos st

theorem returned_of {caller : String} (h : Taking s → Returned prm sp src caller s pos st) :
    Returned prm sp src caller s pos st :=
  ⟨fun kind e he => (h (.inl ⟨kind, .inl ⟨e, he⟩⟩)).outcome kind e he, fun kind => (h (.inr kind)).scrutinee kind,
    fun kind tuple => (h (.inl ⟨kind, .inr tuple⟩)).listed kind tuple,
    fun kind tuple => (h (.inl ⟨kind, .inr tuple⟩)).named kind tuple⟩

theorem Returned.keeps {caller : String} {T : State σ} (h : Returned prm sp src caller s pos st) (k : Keeps st T) :
    Returned prm sp src caller s pos T := by
  refine ⟨fun kind e he => ?_, fun kind => ?_, fun kind tuple dc called t way =>
    k.value (h.listed kind tuple dc called t way), h.named⟩
  · obtain ⟨dc, called, enters, val⟩ := h.outcome kind e he
    exact ⟨dc, called, enters, k.value val⟩
  · obtain ⟨c, dc, found, called, val⟩ := h.scrutinee kind
    exact ⟨c, dc, found, called, k.value val⟩

theorem reached_stable : Stable (Reached prm sp src f pos phase) :=
  fun _ _ k h => ⟨h.parts, fun one s0 hs taking => (h.result one s0 hs taking).keeps k⟩

/-- A statement that takes a call's result is none of these. -/
theorem taking_not (h : Taking s) {d : String} (is : s.prod = d)
    (no : d = "loop_stmt" ∨ d = "expr_stmt" ∨ d = "return_stmt") : False := by
  have none' : testKind? s = none := by
    rcases no with rfl | rfl | rfl <;> simp [testKind?, valueForm?, is]
  have kind : (testKind? s).getD s.prod = d := by
    rw [none']
    exact is
  rcases h with ⟨k, _⟩ | k <;> (rw [kind] at k; rcases no with rfl | rfl | rfl <;> exact absurd k (by decide))

/-! ## A row that is no stage of a result list -/

theorem unstaged_held (hs : stmtAt f.body pos = some s0) (stage : listStage? prm src f.name s0.stmt phase = none) :
    heldMoves prm src f pos phase = (statementMove? prm src f.name (scopeAt f pos) s0.stmt).toList := by
  unfold heldMoves
  rw [hs]
  dsimp only
  rw [stage]

theorem unstaged_leaving (hs : stmtAt f.body pos = some s0) (stage : listStage? prm src f.name s0.stmt phase = none) :
    leavingSlots prm src f pos phase = (phase == afterPartMove) := by
  unfold leavingSlots
  rw [hs, Option.bind_some, stage]
  exact Bool.or_false _

theorem slots_first (zero : phase = 0) : slotsAt prm src f pos phase = heldMoves prm src f pos phase := by
  unfold slotsAt
  refine ite_eq_left ?_
  unfold hasSlots
  rw [zero] <;> rfl

theorem slots_second (leaves : leavingSlots prm src f pos phase = true) :
    slotsAt prm src f pos phase = heldMoves prm src f pos phase := by
  unfold slotsAt
  refine ite_eq_left ?_
  unfold hasSlots
  rw [leaves, Bool.or_true, Bool.true_or]

/-- No stage of a result list has a part move's second phase. -/
theorem second_unstaged (prm : RowParams) (src : Source) (f : SourceFn) (s0 : Tree) :
    listStage? prm src f.name s0.stmt afterPartMove = none := by
  cases h : listStage? prm src f.name s0.stmt afterPartMove with
  | none => rfl
  | some x =>
    rcases (stage_return h).2.1 with e | e <;> exact absurd e (by decide)

/-! ## The types an edge gives -/

section Rows

variable (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
include reads hf

/-- The statement at a position is its own statement. -/
theorem stmt_bare_at (hs : stmtAt f.body pos = some s0) : s0.stmt.prod ≠ "stmt" :=
  stmt_bare (down_stmtAt (each_down Derived) (body_derived reads hf) hs)

variable (map : MapRead prm sp src f rootTy pageTy)
include laws map

/-- Each edge of a point's row gives its roots the types the point wants, and
leaves the slots that go with the row, or hands them to where a transfer
waits for a join. -/
theorem row_good (here : pt.pos ∈ fnPositions f) (w : WF st) (typed : Typed (Want prm sp src f pt.pos pt.phase) st)
    (res : Reached prm sp src f pt.pos pt.phase st) :
    ∀ e ∈ symEdgesOf prm sp src f pt,
      RowGood (Want prm sp src f pt.pos pt.phase) (goneOn prm src f e pt.pos pt.phase) st e := by
  unfold symEdgesOf goneOn
  split
  · intro e he
    cases he
  · next s0 hs =>
    have bare := stmt_bare_at reads hf hs
    have sub : ∀ r ty, Clean prm sp src f r ty → Want prm sp src f pt.pos pt.phase r ty := fun _ _ h => h.want _ _
    dsimp only
    split
    · next es i second stage =>
      rw [save_index hs stage]
      exact fun e he => (listEdges_row reads laws hf map here hs stage w typed _ e he).fewer _
    · next staged =>
      have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
        Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
      rw [save_index hs stage]
      have held := unstaged_held hs stage
      have leaves := unstaged_leaving hs stage
      split
      · next none_ =>
        rw [none_] at held
        rw [gone_nil (.inl held)]
        have base : RowReads prm sp src f pt.pos noMove True (scopeReads prm sp src f pt.pos) :=
          have walks : WalkReads prm sp src f pt.pos noMove (scopeReads prm sp src f pt.pos) := scope_walks
          ⟨walks.exprs, walks.atoms, fun _ => walks⟩
        intro e he
        refine RowGood.fewer ((stmtEdges_good reads laws hf _ (P := True) (B := nameTy sp f pt.pos noMove rootTy)
          { types := types_plain reads laws hf map here hs base rfl
            now := fun _ => trivial
            rooted := fun _ t wt tt => scope_rooted reads hf map here wt tt
            wf := w
            typed := typed
            self := stmt_same bare
            returned := fun one => returned_of fun taking => ?_ } e he).row sub) _
        have := res.result one s0 hs
        have ordinary : s0.stmt.prod ≠ "return_stmt" := fun eq => taking_not taking eq (.inr (.inr rfl))
        simp [statementMove?, stagedList?, ordinary] at none_
        rw [rowStmt_none none_] at this
        exact this taking
      · next m moves =>
        rw [moves] at held
        have moves := statementMove_some moves
        have held : heldMoves prm src f pt.pos pt.phase = [m] := held
        have mem : m ∈ heldMoves prm src f pt.pos pt.phase := by
          rw [held]
          exact List.mem_cons_self
        have self : m.stmt.stmt = m.stmt := stmt_same (by rw [partMove_prod moves]; exact bare)
        split
        · next first =>
          have zero : pt.phase = 0 := eq_of_beq first
          have out : leavingSlots prm src f pt.pos pt.phase = false := by
            rw [leaves, zero] <;> rfl
          rw [gone_nil (.inr out)]
          split
          · next acts _ made =>
            intro e he
            cases List.mem_singleton.1 he
            refine RowGood.fewer ?_ _
            refine ⟨fun _ => ⟨acts, [], ?_, fun h => absurd rfl h, fun formed => ?_, fun _ h => (by cases h)⟩,
              fun _ h => (nomatch h), fun _ h => (nomatch h), fun h => (nomatch h), fun _ h => (nomatch h)⟩
            · unfold leaving
              rw [List.map_nil, List.append_nil]
            · exact parts_wanted reads laws hf map here (m := m) (index := none)
                (save_index hs stage) (by rw [slots_first zero]; exact mem) made w typed formed
          · intro e he
            cases he
        · next other =>
          split
          · next second =>
            have out : leavingSlots prm src f pt.pos pt.phase = true := leaves.trans second
            have H := held_read reads hf map here mem (res.parts out m mem)
            rw [gone_of held out, save_index hs stage]
            intro e he
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
            exact (stmtEdges_good (pt := { pt with phase := 0 }) reads laws hf _ (P := True)
              (B := nameTy sp f pt.pos m rootTy) (rd := heldReads m pt.pos (scopeReads prm sp src f pt.pos))
              { types := types_second reads laws hf map here hs ⟨fun _ => rfl, H.atoms, fun _ => second_walks H⟩ moves
                now := fun _ => trivial
                rooted := fun _ t wt tt => second_rooted reads hf map here wt tt mem H
                wf := w
                typed := typed
                self := self
                returned := fun one => absurd (show (0 : Nat) = 1 from one) (by decide) } e0 he0).second sub
              (m.names pt.pos) pt
          · next also =>
            have out : leavingSlots prm src f pt.pos pt.phase = false := leaves.trans (Bool.eq_false_iff.2 also)
            have all := held_reads (body_derived reads hf) hs mem
            rw [gone_nil (.inr out)]
            intro e he
            refine RowGood.fewer ((stmtEdges_good reads laws hf _ (P := False) (B := nameTy sp f pt.pos m rootTy)
              (rd := heldReads m pt.pos (scopeReads prm sp src f pt.pos))
              { types := types_second reads laws hf map here hs
                  ⟨fun _ => rfl, fun x hx => ⟨(all x hx).1, (all x hx).2.1⟩, fun h => h.elim⟩ moves
                now := fun zero => other (by rw [zero]; rfl)
                rooted := fun h => h.elim
                wf := w
                typed := typed
                self := self
                returned := fun one => returned_of fun taking => ?_ } e he).row sub) _
            have := res.result one s0 hs
            rw [rowStmt_some moves] at this
            exact this taking

omit laws map in
/-- An edge to phase 1 of a statement that takes a call's result there is the
statement's own, from the row that evaluates it, and takes that result. -/
theorem takes_back {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src f pt) (none_ : e.exit = none)
    (one : e.dst.phase = 1) {s1 : Tree} (h1 : stmtAt f.body e.dst.pos = some s1)
    (taking : Taking (rowStmt f e.dst.pos s1)) : (e.dst.pos = pt.pos ∧ pt.phase = evalPhase f pt.pos) ∧
      Takes prm sp src f.name (rowStmt f e.dst.pos s1) e.dst.pos e := by
  have prod : prodAt f.body e.dst.pos = some (rowStmt f e.dst.pos s1).prod := by
    unfold prodAt
    rw [h1, rowStmt_prod] <;> rfl
  rcases (symEdges_land prm sp src e he none_).result one with h | h | ⟨same, first⟩
  · exact (taking_not taking (Option.some.inj (prod.symm.trans h)) (.inl rfl)).elim
  · exact (taking_not taking (Option.some.inj (prod.symm.trans h)) (.inr (.inl rfl))).elim
  refine ⟨⟨same, first⟩, ?_⟩
  rw [same] at h1 taking prod ⊢
  have still : prodAt f.body pt.pos ≠ some "loop_stmt" := fun h =>
    taking_not taking (Option.some.inj (prod.symm.trans h)) (.inl rfl)
  have stage : listStage? prm src f.name s1.stmt pt.phase = none := by
    cases h : listStage? prm src f.name s1.stmt pt.phase with
    | none => rfl
    | some x => exact (taking_not taking ((rowStmt_prod f pt.pos s1).trans (stage_return h).1) (.inr (.inr rfl))).elim
  have derived := stmt_derived reads hf h1
  unfold evalPhase at first
  rw [h1, Option.bind_some] at first
  unfold symEdgesOf at he
  rw [h1] at he
  dsimp only at he
  rw [stage] at he
  dsimp only at he
  have ordinary : s1.stmt.prod ≠ "return_stmt" := fun eq =>
    taking_not taking ((rowStmt_prod f pt.pos s1).trans eq) (.inr (.inr rfl))
  have raw : statementMove? prm src f.name (scopeAt f pt.pos) s1.stmt = partMove? (scopeAt f pt.pos) s1.stmt := by
    simp [statementMove?, stagedList?, ordinary]
  rw [raw] at he
  cases moves : partMove? (scopeAt f pt.pos) s1.stmt with
  | none =>
    rw [moves] at he first
    rw [rowStmt_none moves] at taking ⊢
    exact stmtEdges_back prm sp src _ _ still first taking
      (fun c found kind => propagates_alone derived.self (kind_plain kind (by decide) (by decide))
        (fun k hk => ⟨k, hk, rfl⟩) found) e he none_ same one
  | some m =>
    rw [moves] at he first
    have first : pt.phase = afterPartMove := first
    rw [rowStmt_some moves] at taking ⊢
    dsimp only at he
    rw [ite_eq_right (by rw [first]; decide), ite_eq_left (by rw [first]; rfl)] at he
    obtain ⟨e0, he0, eq⟩ := List.mem_map.1 he
    have parts : e.exit = e0.exit ∧ e.dst = e0.dst ∧ e.passed = e0.passed ∧
        ∀ c, e0.call = some c → ∃ after, e.call = some { c with after } := by
      rw [← eq]
      split
      · next c hc =>
        refine ⟨rfl, rfl, rfl, fun c' h => ?_⟩
        cases hc.symm.trans h
        exact ⟨_, rfl⟩
      · next hc =>
        refine ⟨rfl, rfl, rfl, fun c' h => ?_⟩
        cases hc.symm.trans h
    obtain ⟨exit, dst, passed, calls⟩ := parts
    obtain ⟨none', c, call, name, gives⟩ := stmtEdges_back (pt := { pt with phase := 0 }) prm sp src _ _ still rfl taking
      (fun c found kind => by
        have is := kind_plain kind (by decide) (by decide)
        have is1 : s1.stmt.prod = "let_stmt" := (partMove_prod moves).symm.trans is
        exact propagates_alone derived.self is1 (let_kids (root_of derived) moves is1) found) e0 he0
      (exit.symm.trans none_) ((congrArg (·.pos) dst).symm.trans same) ((congrArg (·.phase) dst).symm.trans one)
    obtain ⟨after, call'⟩ := calls c call
    exact ⟨passed.trans none', _, call', name, gives⟩

end Rows

/-! ## The slots an edge hands on -/

/-- An edge to a phase of its own statement. -/
theorem mk_at {established : List String} {k p : Nat} {passed : List Passed} {acts : List (Act σ)}
    {owns : List (String × String)} {e : SymEdge σ} (hs : stmtAt f.body pt.pos = some s0)
    (he : e ∈ mkEdge f pt established k (some ((pt.pos, p), passed)) acts none owns) :
    e.dst.pos = pt.pos ∧ e.dst.phase = p ∧ e.passed = passed ∧ e.call = none ∧
      e.acts = acts ++ (leavingRootsBy posInfo f pt.pos pt.phase pt.pos p established).map Act.leave := by
  unfold mkEdge at he
  rw [Option.map_some, stays_here hs] at he
  obtain ⟨x, hx, eq⟩ := List.mem_map.1 he
  cases List.mem_singleton.1 hx
  cases eq
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The saving edge resumes this item. All other item edges advance,
including the edge whose result comes from a call. -/
theorem item_destination {es : List Tree} {i : Nat} {second : Bool} {fuel : Nat} {rd : ActReads σ}
    (hs : stmtAt f.body pt.pos = some s0) :
    ∀ e ∈ listEdges prm sp src f pt rd fuel es i second,
      e.passed = [] ∧ e.dst.pos = pt.pos ∧
        (e.dst.phase = afterListed es.length i ∨ e.dst.phase = 20 + 2 * i + 1) := by
  let P := fun e : SymEdge σ => e.passed = [] ∧ e.dst.pos = pt.pos ∧
    (e.dst.phase = afterListed es.length i ∨ e.dst.phase = 20 + 2 * i + 1)
  have made : ∀ p, (p = afterListed es.length i ∨ p = 20 + 2 * i + 1) →
      ∀ acts call owns, ∀ e ∈ mkEdge (σ := σ) f pt [] 0 (some ((pt.pos, p), [])) acts call owns, P e := by
    intro p hp acts call owns e he
    unfold mkEdge at he
    rw [Option.map_some, stays_here hs] at he
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp he
    cases List.mem_singleton.mp hx
    cases eq
    cases call <;> exact ⟨rfl, rfl, hp⟩
  unfold listEdges
  extract_lets nm value
  have delivers : ∀ r x ends, ∀ e ∈ value r x ends, P e := by
    intro r x ends
    simp only [value]
    split
    · split
      · exact made _ (.inl rfl) _ _ _
      · exact fun _ h => by cases h
    · split
      · intro e he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
        exact made _ (.inl rfl) _ _ _ d hd
      · exact fun _ h => by cases h
    · exact fun _ h => by cases h
    · split
      · exact made _ (.inl rfl) _ _ _
      · exact fun _ h => by cases h
  split
  · exact fun _ h => by cases h
  · dsimp only [listedItem, ListedItem.resume]
    split
    · exact delivers _ _ _
    · split
      · exact delivers _ _ _
      · split
        · exact made _ (.inr rfl) _ _ _
        · exact fun _ h => by cases h

theorem saved_stage {i : Nat} (idx : saveIndex prm src f pos phase = some i) :
    ∃ s, stmtAt f.body pos = some s ∧ ∃ es second,
      listStage? prm src f.name s.stmt phase = some (es, i, second) := by
  unfold saveIndex at idx
  obtain ⟨⟨es, j, second⟩, found, rfl⟩ := Option.map_eq_some_iff.mp idx
  obtain ⟨s, hs, stage⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨s, hs, es, second, stage⟩

/-- Edges that go on, if at all, at a later phase of the same statement that
finishes its return. -/
def Finishes (pos : SPos) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, e.exit = none → e.passed = [] ∧ e.dst.pos = pos ∧ Finishing e.dst.phase

/-- A row of a return past its items goes on, if at all, at a later phase of
the same statement that finishes the return. -/
theorem return_goes {s : Tree} {rd : ActReads σ} {fuel : Nat} (hs : stmtAt f.body pt.pos = some s0)
    (kind : s.prod = "return_stmt") (zero : pt.phase ≠ 0) (low : pt.phase < 20) :
    Finishes pt.pos (stmtEdges prm sp src f pt s rd fuel) := by
  have self : s.stmt = s := stmt_same (by rw [kind]; decide)
  have unstarted : spawnBinding? s = none := by simp [spawnBinding?, self, kind]
  have test : (testKind? s).getD s.prod = "return_stmt" := by
    rw [show testKind? s = none by simp [testKind?, valueForm?, kind], Option.getD_none, kind]
  have hNil : Finishes (σ := σ) pt.pos [] := fun _ h => by cases h
  have hMade : ∀ p, Finishing p → ∀ k acts call owns,
      Finishes pt.pos (mkEdge (σ := σ) f pt [] k (some ((pt.pos, p), [])) acts call owns) := by
    intro p fin k acts call owns e he _
    unfold mkEdge at he
    rw [Option.map_some, stays_here hs] at he
    obtain ⟨x, hx, eq⟩ := List.mem_map.mp he
    cases List.mem_singleton.mp hx
    cases eq
    cases call <;> exact ⟨rfl, rfl, fin⟩
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hReturned : ∀ x ∈ returned, ∃ p, Finishing p ∧ x.1 = ((pt.pos, p), []) := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    have cases_ := Formed.leavesVia_cases via
    exact ⟨p, by unfold Finishing; omega, rfl⟩
  have hEnding : ∀ k acts call, Finishes pt.pos (ending k acts call) := by
    intro k acts call e he none_
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    cases none_
  have hReturning : ∀ k acts, Finishes pt.pos (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · intro e he
      obtain ⟨⟨q, rest⟩, hq, mem⟩ := List.mem_flatMap.mp he
      obtain ⟨p, fin, eq⟩ := hReturned _ hq
      have eq : q = ((pt.pos, p), []) := eq
      subst eq
      exact hMade p fin _ _ _ _ e mem
  have hReturningCall : ∀ k dc after, Finishes pt.pos (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact hNil
    · intro e he
      obtain ⟨⟨q, rest⟩, hq, mem⟩ := List.mem_flatMap.mp he
      obtain ⟨p, fin, eq⟩ := hReturned _ hq
      have eq : q = ((pt.pos, p), []) := eq
      subst eq
      simp only [callEdge, callEdgeWith] at mem
      split at mem
      · exact hMade p fin _ _ _ _ e mem
      · cases mem
  have hCompleted : ∀ acts owns, Finishes pt.pos (edge 0 (some ((pt.pos, 13), [])) acts none owns) := fun _ _ =>
    hMade 13 (by unfold Finishing; omega) _ _ _ _
  have noSite : site = none := by simp [site, unstarted]
  have other : ∀ {d : String} {es : List (SymEdge σ)}, (testKind? s).getD s.prod = d → d ≠ "return_stmt" → Finishes pt.pos es :=
    fun is ne => absurd (is.symm.trans test) ne
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  rw [ite_eq_right (show ¬leavePhase 0 ≤ pt.phase by unfold leavePhase; omega)]
  clear test
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals
    with_reducible repeat' first
      | exact hNil
      | exact hEnding _ _ _
      | exact hReturning _ _
      | exact hReturningCall _ _ _
      | exact hCompleted _ _
      | exact other (by first | assumption | (subst_vars; assumption)) (by decide)
      | exact absurd (by first | assumption | (subst_vars; assumption)) zero
      | exact absurd noSite (Option.some_ne_none _)
      | split
      | dsimp only

/-- An operand an item saved is wanted wherever a row past the items goes. -/
theorem late_carried {e : SymEdge σ} {r : String} {ty : σ.Ty}
    (idx : saveIndex prm src f pt.pos pt.phase = none)
    (he : e ∈ symEdgesOf prm sp src f pt) (none_ : e.exit = none)
    (want : Want prm sp src f pt.pos pt.phase r ty) (earlier : Earlier prm sp src f pt.pos pt.phase r ty) :
    e.passed = [] ∧ Finishing e.dst.phase ∧ Want prm sp src f e.dst.pos e.dst.phase r ty := by
  obtain ⟨j, saved, origin, _, rest⟩ := earlier
  obtain ⟨s, hs, es, second, stage⟩ := saved_stage origin
  have kind := (stage_return stage).1
  have found : ∃ es', stagedList? prm src f.name s.stmt = some es' := by
    unfold listStage? at stage
    obtain ⟨es', staged, _⟩ := Option.bind_eq_some_iff.mp stage
    exact ⟨es', staged⟩
  obtain ⟨es', staged⟩ := found
  have past : listStage? prm src f.name s.stmt pt.phase = none := by
    cases h : listStage? prm src f.name s.stmt pt.phase with
    | none => rfl
    | some x => rw [save_index hs h] at idx; cases idx
  have range : pt.phase ≠ 0 ∧ pt.phase < 20 := by
    unfold listStage? at past
    rw [staged, Option.bind_some] at past
    split at past
    · cases past
    · split at past
      · cases past
      · omega
  unfold symEdgesOf at he
  simp only [hs, past, statementMove?, staged, Option.isSome_some, ↓reduceIte] at he
  obtain ⟨passed, here, fin⟩ := return_goes hs kind range.1 range.2 e he none_
  refine ⟨passed, fin, ?_⟩
  rw [here]
  refine ⟨want.binding, want.referent, want.kind, fun _ => .inr ⟨j, saved, origin, fun i now => ?_, rest⟩⟩
  have out : listStage? prm src f.name s.stmt e.dst.phase = none := by
    unfold listStage?
    unfold Finishing at fin
    rw [staged, Option.bind_some]
    split
    · omega
    · split
      · omega
      · rfl
  rw [save_index hs out] at now
  cases now

theorem off_gone {e : SymEdge σ} {r : String} (idx : saveIndex prm src f pos phase = none)
    (off : r ∉ goneOn prm src f e pos phase) (away : e.dst.phase ≠ 16) : r ∉ goneAt prm src f pos phase := by
  simpa only [goneOn, beq_eq_false_iff_ne.mpr away, idx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using off

theorem stage_carried {i : Nat} {e : SymEdge σ} {r : String} {ty : σ.Ty}
    (idx : saveIndex prm src f pt.pos pt.phase = some i)
    (he : e ∈ symEdgesOf prm sp src f pt) (want : Want prm sp src f pt.pos pt.phase r ty) :
    e.passed = [] ∧ e.dst.phase ≠ 0 ∧ Want prm sp src f e.dst.pos e.dst.phase r ty := by
  obtain ⟨s, hs, es, second, stage⟩ := saved_stage idx
  unfold symEdgesOf at he
  simp only [hs, stage] at he
  obtain ⟨passed, here, dest⟩ := item_destination hs e he
  rw [here]
  have next := (stage_next stage).2
  have range := (stage_return stage).2.1
  unfold afterListed at dest
  have later : e.dst.phase = 17 ∨ 20 ≤ e.dst.phase ∧ i ≤ (e.dst.phase - 20) / 2 := by
    split at dest <;> omega
  have collected : listStage? prm src f.name s.stmt 17 = none := by
    unfold listStage?
    cases stagedList? prm src f.name s.stmt <;> rfl
  refine ⟨passed, by omega, want.binding, want.referent, want.kind, fun slot => ?_⟩
  rcases want.slot slot with ⟨m, hm, x, hx, eq, rest⟩ | ⟨j, saved, origin, before, rest⟩
  · rw [idx] at eq
    rcases later with pack | ⟨large, le⟩
    · refine .inr ⟨i, pt.phase, idx, fun k now => ?_, m, slots_held hm, x, hx, eq, rest⟩
      rw [pack, save_index hs collected] at now
      cases now
    have stage' := next _ large
    have idx' := save_index hs stage'
    rw [Option.map_some] at idx'
    rcases Nat.eq_or_lt_of_le le with same | lt
    · refine .inl ⟨m, ?_, x, hx, ?_, rest⟩
      · rw [stage_slots hs stage', stage_held hs stage', ← same]
        rw [stage_slots hs stage, stage_held hs stage] at hm
        exact hm
      · rw [idx', ← same]
        exact eq
    · refine .inr ⟨i, pt.phase, idx, fun k now => ?_, m, slots_held hm, x, hx, eq, rest⟩
      have same : (e.dst.phase - 20) / 2 = k := Option.some.inj (idx'.symm.trans now)
      omega
  · refine .inr ⟨j, saved, origin, ?_, rest⟩
    intro k now
    rcases later with pack | ⟨large, le⟩
    · rw [pack, save_index hs collected] at now
      cases now
    have lt := before i idx
    have same : (e.dst.phase - 20) / 2 = k := Option.some.inj ((save_index hs (next _ large)).symm.trans now)
    omega

/-- No edge goes on past the join of a transfer: its row ends the activation. -/
theorem not_joined {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src f pt) (none_ : e.exit = none) :
    pt.phase ≠ 16 := by
  intro joined
  cases hs : stmtAt f.body pt.pos with
  | none =>
    unfold symEdgesOf at he
    rw [hs] at he
    cases he
  | some s0 => exact (CallEdges.symEdges_ended hs joined e he).2 none_

/-- An edge to where a transfer waits for a join hands on the slots of its
statement. -/
theorem slots_joined {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src f pt) (none_ : e.exit = none)
    (wait : e.dst.phase = 16) : e.dst.pos = pt.pos ∧
      slotsAt prm src f pt.pos e.dst.phase = heldMoves prm src f pt.pos pt.phase ∧
      saveIndex prm src f pt.pos e.dst.phase = saveIndex prm src f pt.pos pt.phase := by
  obtain ⟨here, unstaged⟩ := (symEdges_land prm sp src e he none_).joined wait
  refine ⟨here, ?_⟩
  cases hs : stmtAt f.body pt.pos with
  | none =>
    unfold symEdgesOf at he
    rw [hs] at he
    cases he
  | some s0 =>
    have slots : slotsAt prm src f pt.pos e.dst.phase = heldMoves prm src f pt.pos e.dst.phase := by
      unfold slotsAt
      refine ite_eq_left ?_
      unfold hasSlots
      rw [wait] <;> rfl
    have before := unstaged s0 (by rw [here]; exact hs)
    constructor
    · rw [slots, unstaged_held hs (CallEdges.stage_joined wait), unstaged_held hs before]
    · rw [save_index hs (CallEdges.stage_joined wait), save_index hs before]

/-- The join of a transfer is no loop's first point. -/
theorem joined_unlooped (body : List Tree) (pos : SPos) : Formed.entryLoop body pos 16 = none := by
  unfold Formed.entryLoop
  rw [ite_eq_right (fun h => absurd h.1 (by decide)), ite_eq_right (fun h => absurd h.1 (by decide))]
  split
  · exact ite_eq_right fun h => h.2.elim (fun h => absurd h.1 (by decide)) fun h => absurd h.1 (by decide)
  · rfl

/-- A part move's first row goes on at its second, which has its slots and is no
statement's first row. -/
theorem slots_carried {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src f pt) (alive : pt.phase ≠ 16)
    (stays : leavingSlots prm src f pt.pos pt.phase = false) (some_ : slotsAt prm src f pt.pos pt.phase ≠ []) :
    e.passed = [] ∧ e.dst.pos = pt.pos ∧
      slotsAt prm src f pt.pos e.dst.phase = slotsAt prm src f pt.pos pt.phase ∧
      saveIndex prm src f pt.pos e.dst.phase = saveIndex prm src f pt.pos pt.phase ∧ e.dst.phase ≠ 0 := by
  unfold symEdgesOf at he
  cases hs : stmtAt f.body pt.pos with
  | none =>
    rw [hs] at he
    cases he
  | some s0 =>
    rw [hs] at he
    dsimp only at he
    cases stage : listStage? prm src f.name s0.stmt pt.phase with
    | some x =>
      obtain ⟨es, i, second⟩ := x
      have held := stage_held hs stage
      have slots := stage_slots hs stage
      have first : second = false := (stage_leaving hs stage).symm.trans stays
      subst first
      rw [stage] at he
      dsimp only at he
      rw [slots, held] at some_ ⊢
      have stage' := (stage_next stage).2 (20 + 2 * i + 1) (by omega)
      have at_ : (20 + 2 * i + 1 - 20) / 2 = i := by omega
      dsimp only at stage'
      rw [at_] at stage'
      unfold listEdges at he
      dsimp only at he
      cases elem : es[i]? with
      | none =>
        rw [elem] at some_
        exact absurd rfl some_
      | some e1 =>
        rw [elem] at he some_
        rw [Option.bind_some] at some_ ⊢
        dsimp only [listedItem, ListedItem.resume] at he
        cases moves : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e1]) with
        | none =>
          rw [moves] at some_
          exact absurd rfl some_
        | some m =>
          rw [moves] at he
          dsimp only at he
          rw [ite_eq_right (by decide)] at he
          split at he
          · obtain ⟨here, phase, passed, _⟩ := mk_at hs he
            rw [phase]
            refine ⟨passed, here, ?_, ?_, by omega⟩
            · rw [stage_slots hs stage', stage_held hs stage', elem, Option.bind_some, moves]
            · rw [save_index hs stage', save_index hs stage] <;> rfl
          · cases he
    | none =>
      have held := unstaged_held hs stage
      have zero : pt.phase = 0 := by
        have leaves := unstaged_leaving hs stage
        rw [stays] at leaves
        cases h : pt.phase == 0 with
        | true => exact eq_of_beq h
        | false =>
          refine absurd (ite_eq_right ?_) some_
          unfold hasSlots
          rw [h, beq_eq_false_iff_ne.2 alive, stays, hs, Option.bind_some, stage]
          decide
      rw [slots_first zero, held] at some_ ⊢
      rw [stage] at he
      dsimp only at he
      cases moves : statementMove? prm src f.name (scopeAt f pt.pos) s0.stmt with
      | none =>
        rw [moves] at some_
        exact absurd rfl some_
      | some m =>
        rw [moves] at he
        dsimp only at he
        rw [ite_eq_left (by rw [zero]; rfl)] at he
        split at he
        · cases List.mem_singleton.1 he
          have second := second_unstaged prm src f s0
          refine ⟨rfl, rfl, ?_, ?_, show afterPartMove ≠ 0 by decide⟩
          · show slotsAt prm src f pt.pos afterPartMove = _
            rw [slots_second ((unstaged_leaving hs second).trans rfl), unstaged_held hs second, moves]
          · show saveIndex prm src f pt.pos afterPartMove = _
            rw [save_index hs second, save_index hs stage]
        · cases he

/-! ## A counted loop's preheader -/

/-- What is in scope at the loop's header stays where the preheader enters the
loop. -/
theorem header_stays (hs : stmtAt f.body pos = some s0) {r : String} (there : r ∈ scopeOfPoint f pos 2)
    {established : List String} : r ∉ leavingRootsBy posInfo f pos phase pos 2 established := by
  intro h
  have there : r ∈ pointScopeBy posInfo f pos 2 := by
    have e : pointScopeBy posInfo f pos 2 = scopeOfPoint f pos 2 := by
      unfold pointScopeBy posInfo
      rw [hs]
      rfl
    rw [e]
    exact there
  unfold leavingRootsBy at h
  have out : (!(pointScopeBy posInfo f pos 2).contains r) = true := (List.mem_filter.1 h).2
  rw [List.contains_iff_mem.2 there] at out
  cases out

/-- The loop's binder is in scope at its header. -/
theorem binder_scope (hs : stmtAt f.body pos = some s0) (bare : s0.stmt.stmt = s0.stmt) (is : s0.stmt.prod = "for_stmt")
    {x : String} (one : bindsIn s0.stmt 0 = [x]) : binderName x (pos ++ [0]) ∈ scopeOfPoint f pos 2 := by
  have binds : bindsIn s0 0 = [x] := by
    rw [← one]
    unfold bindsIn
    rw [bare]
  unfold scopeOfPoint
  rw [hs]
  dsimp only
  rw [is, ite_eq_left (by decide)]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  unfold boundIn
  rw [binds]
  exact List.mem_cons_self

/-- So are its captures of the endpoints. -/
theorem capture_scope (hs : stmtAt f.body pos = some s0) (is : s0.stmt.prod = "for_stmt") {r : String}
    (capture : r ∈ countedCaptures pos) : r ∈ scopeOfPoint f pos 2 := by
  unfold scopeOfPoint
  rw [hs]
  dsimp only
  rw [is, ite_eq_left (by decide)]
  exact List.mem_append_left _ (List.mem_append_right _ capture)

/-- What an edge that binds a counted loop's binder does: once the endpoints
are evaluated it captures them, and gives the binder the lower one. -/
def Binds (x root : String) (q : SPos) (e : SymEdge σ) : Prop :=
  e.call = none ∧ e.passed = [.header q] ∧ ∃ pre l u v1 v2 ver rest,
    e.acts = (pre ++ [Act.declare "#lower" (hiddenName "lower" q) l v1,
      .declare "#upper" (hiddenName "upper" q) u v2, .declare x root l ver]) ++ leaving rest ∧
    root ∉ rest ∧ hiddenName "lower" q ∉ rest ∧ hiddenName "upper" q ∉ rest

set_option maxHeartbeats 1000000 in
theorem stmtEdges_binds {rd : ActReads σ} {fuel : Nat} (hs : stmtAt f.body pt.pos = some s0) (bare : s0.stmt.stmt = s0.stmt)
    (is : s0.stmt.prod = "for_stmt") {x : String} (one : bindsIn s0.stmt 0 = [x]) (zero : pt.phase = 0) :
    ∀ e ∈ stmtEdges prm sp src f pt s0.stmt rd fuel, Binds x (binderName x (pt.pos ++ [0])) pt.pos e := by
  have kind : (testKind? s0.stmt).getD s0.stmt.prod = "for_stmt" := by
    have none_ : testKind? s0.stmt = none := by simp [testKind?, valueForm?, is]
    rw [none_]
    exact is
  have enters : ∀ {pre : List (Act σ)} {l u v1 v2 ver : String} {owns : List (String × String)},
      ∀ e ∈ mkEdge f pt [] 0 (some ((pt.pos, 2), [.header pt.pos]))
        (pre ++ [Act.declare "#lower" (hiddenName "lower" pt.pos) l v1,
          .declare "#upper" (hiddenName "upper" pt.pos) u v2,
          .declare x (binderName x (pt.pos ++ [0])) l ver]) none owns,
        Binds x (binderName x (pt.pos ++ [0])) pt.pos e := by
    intro pre l u v1 v2 ver owns e he
    obtain ⟨_, _, passed, call, acts⟩ := mk_at hs he
    exact ⟨call, passed, pre, l, u, v1, v2, ver, _, acts, header_stays hs (binder_scope hs bare is one),
      header_stays hs (capture_scope hs is (List.mem_cons_of_mem _ List.mem_cons_self)),
      header_stays hs (capture_scope hs is List.mem_cons_self)⟩
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ {as bs : List (Act σ)} {l u v1 v2 ver : String},
      ∀ e ∈ edge 0 (some ((pt.pos, 2), [.header pt.pos]))
        (as ++ bs ++ [.declare "#lower" (hiddenName "lower" pt.pos) l v1,
          .declare "#upper" (hiddenName "upper" pt.pos) u v2,
          .declare x (binderName x (pt.pos ++ [0])) l ver]) none [],
        Binds x (binderName x (pt.pos ++ [0])) pt.pos e := by
    intro as bs l u v1 v2 ver e he
    exact enters (pre := as ++ bs) (l := l) (u := u) (v1 := v1) (v2 := v2) (ver := ver) (owns := []) e he
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone armSteps
  have early : ¬leavePhase 0 ≤ pt.phase := by
    rw [zero]
    decide
  rw [ite_eq_right early]
  clear early
  generalize dispatched : (testKind? s0.stmt).getD s0.stmt.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals first
    | exact absurd (at_.symm.trans zero) (by decide)
    | exact absurd (dispatched.symm.trans kind) (by decide)
    | (with_reducible exact fun _ h => absurd h List.not_mem_nil)
    | skip
  split
  · next binds =>
    cases one.symm.trans binds
    split
    · split
      · exact hEdge
      · exact fun _ h => absurd h List.not_mem_nil
    · exact fun _ h => absurd h List.not_mem_nil
  · exact fun _ h => absurd h List.not_mem_nil

/-- The edge that enters a counted loop from its preheader binds the loop's
binder. -/
theorem binder_bound (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (hs : stmtAt f.body pt.pos = some s0)
    (is : s0.stmt.prod = "for_stmt") {x : String} (one : bindsIn s0.stmt 0 = [x]) (zero : pt.phase = 0) {e : SymEdge σ}
    (he : e ∈ symEdgesOf prm sp src f pt) (headed : e.passed ≠ []) :
    Binds x (binderName x (pt.pos ++ [0])) pt.pos e := by
  have stage : listStage? prm src f.name s0.stmt pt.phase = none := by
    cases h : listStage? prm src f.name s0.stmt pt.phase with
    | none => rfl
    | some x => exact absurd (is.symm.trans (stage_return h).1) (by decide)
  have bare := stmt_same (stmt_bare_at reads hf hs)
  cases moves : statementMove? prm src f.name (scopeAt f pt.pos) s0.stmt with
  | some m =>
    refine absurd (slots_carried he (by rw [zero]; decide) ?_ ?_).1 headed
    · rw [unstaged_leaving hs stage, zero] <;> rfl
    · rw [slots_first zero, unstaged_held hs stage, moves]
      exact List.cons_ne_nil _ _
  | none =>
    unfold symEdgesOf at he
    rw [hs] at he
    dsimp only at he
    rw [stage] at he
    dsimp only at he
    rw [moves] at he
    exact stmtEdges_binds hs bare is one zero e he

/-- After such an edge's acts the binder's root has a type. -/
theorem Binds.typed (laws : StateLaws σ) {x root : String} {q : SPos} {e : SymEdge σ} (h : Binds x root q e) (w : WF st)
    (formed : st.actsFormed e.acts = true) : ∃ ty, (st.applyAll e.acts).rootTyOf root = some ty := by
  obtain ⟨_, _, pre, l, u, v1, v2, ver, rest, acts, stays, _⟩ := h
  rw [acts, show ∀ a b c : Act σ, pre ++ [a, b, c] = (pre ++ [a, b]) ++ [c] by simp] at formed ⊢
  obtain ⟨w', act, after⟩ := last_formed laws w (formed_append formed).1
  simp only [Act.formedIn, Bool.and_eq_true] at act
  rw [applyAll_append, rootTyOf_leaving, ite_eq_right stays, after]
  obtain ⟨ty, ht⟩ := tyOf_of_has (has_of_isVal act.2)
  refine ⟨ty, (rootTyOf_declare w' (fresh_name act.1.1).new act.2 root).trans ?_⟩
  rw [ite_eq_left rfl]
  exact ht

end Kernel.DescribeProof.RootTypes
