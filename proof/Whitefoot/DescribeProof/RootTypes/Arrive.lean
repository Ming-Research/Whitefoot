module

public import Whitefoot.DescribeProof.RootTypes.Operands

/-!
# Where the edges of a point arrive (#2031)

The second row of a statement that moves a part is a point only its first row
goes to, and the row that takes a call's result at phase 1 is one only the
statement's own call goes to (`symEdges_land`). So what a point's state has
beside the types of its roots, the values the first row holds and the call's
result, comes from one edge. The packing phase requires a list of at least
two results. The phases that finish a return stay at its statement.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Between statements -/

/-- Where a walk between statements arrives: at a phase of a statement's own
start or end, phase 1 only in a loop with an empty body. -/
def Between (body : List Tree) (pos : SPos) (phase : Nat) : Prop :=
  (phase < 8 ∧ phase ≠ 4) ∧ (phase = 1 → prodAt body pos = some "loop_stmt")

theorem between_lit {body : List Tree} {pos : SPos} (phase : Nat) (small : phase < 8) (one : phase ≠ 1)
    (four : phase ≠ 4) : Between body pos phase := ⟨⟨small, four⟩, fun e => absurd e one⟩

theorem resume_between (body : List Tree) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival),
    resumeCore body fuel here b i = some a → Between body a.1.1 a.1.2 := by
  intro fuel
  induction fuel with
  | zero => intro here b i a h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a h
    rw [resumeCore] at h
    cases block : blockAt body b with
    | none => simp [block] at h
    | some ss =>
      have joined : ∀ (k : Option Nat) (r : Option Arrival) (hd : List Passed),
          (if here = true then
            match joinsAt body b ss k with
            | s :: _ => some ((b ++ [s], 5), hd)
            | [] => r
          else r) = some a → (r = some a → Between body a.1.1 a.1.2) → Between body a.1.1 a.1.2 := by
        intro k r hd h rest
        split at h
        · split at h
          · cases h
            exact between_lit 5 (by decide) (by decide) (by decide)
          · exact rest h
        · exact rest h
      simp only [block] at h
      cases key : firstRunnable (ss.drop i) i with
      | some j =>
        simp only [key] at h
        refine joined (some j) _ _ h fun h' => ?_
        cases h'
        exact between_lit 0 (by decide) (by decide) (by decide)
      | none =>
        simp only [key] at h
        refine joined none _ _ h fun h' => ?_
        clear h joined
        cases last : b.getLast? with
        | none => simp [last] at h'
        | some k =>
          simp only [last] at h'
          have climbed : ∀ (r : Option Arrival) (more : List Passed), (∀ a', r = some a' → Between body a'.1.1 a'.1.2) →
              r.map (fun x => (x.1, more ++ x.2)) = some a → Between body a.1.1 a.1.2 := by
            intro r more all e
            obtain ⟨a', found, rfl⟩ := Option.map_eq_some_iff.1 e
            exact all a' found
          split at h'
          · next prod =>
            split at h'
            · exact climbed _ _ (fun a' found => ih _ _ _ a' found) h'
            · cases h'
              exact ⟨⟨show 1 < 8 by decide, show (1 : Nat) ≠ 4 by decide⟩, fun _ => prod⟩
          · cases h'
            exact between_lit 3 (by decide) (by decide) (by decide)
          · cases h'
            exact between_lit 7 (by decide) (by decide) (by decide)
          · exact climbed _ _ (fun a' found => ih _ _ _ a' found) h'
          · exact climbed _ _ (fun a' found => ih _ _ _ a' found) h'
          · cases h'

/-! ## The edges of a statement's row -/

variable {f : SourceFn} {pt : SourcePt}

/-- The phases used to finish a return after producing the result:
release, joins, and the completion of an enclosing atomic statement. -/
def Finishing (phase : Nat) : Prop :=
  phase = 4 ∨ phase = 9 ∨ phase = 12 ∨ phase = 13 ∨ phase = 14

/-- Where an edge of a statement's row may go: to no second row, and to phase 1
of a statement with another only from that statement's own first point. -/
def Lands (body : List Tree) (pt : SourcePt) (pos : SPos) (phase : Nat) : Prop :=
  (Finishing phase ∨ phase = 16 → pos = pt.pos) ∧ phase ≠ 17 ∧ phase ≠ afterPartMove ∧
    (20 ≤ phase → prodAt body pos ≠ some "return_stmt") ∧
    (phase = 1 → prodAt body pos = some "loop_stmt" ∨ prodAt body pos = some "expr_stmt" ∨ pos = pt.pos ∧ pt.phase = 0)

/-- Each place an edge may be asked to go to is such a point. -/
def Into (f : SourceFn) (pt : SourcePt) (q : Option Arrival) : Prop :=
  ∀ a, q = some a → Lands f.body pt a.1.1 a.1.2

theorem Between.lands {pos : SPos} {phase : Nat} (h : Between f.body pos phase) : Lands f.body pt pos phase := by
  obtain ⟨⟨small, four⟩, one⟩ := h
  have away : ¬ (Finishing phase ∨ phase = 16) := by unfold Finishing; omega
  refine ⟨fun e => absurd e away, by omega, fun e => ?_, fun le => absurd le (by omega), fun e => .inl (one e)⟩
  rw [e] at small
  exact absurd small (by decide)

theorem into_between {q : Option Arrival} (h : ∀ a, q = some a → Between f.body a.1.1 a.1.2) : Into f pt q :=
  fun a e => (h a e).lands

theorem into_following {q : SPos} : Into f pt (followingWith f.body q) :=
  into_between fun a h => resume_between _ _ _ _ _ a h

theorem into_enter {q : SPos} {k : Nat} : Into f pt (enterWith f.body q k) :=
  into_between fun a h => resume_between _ _ _ _ _ a h

theorem into_entered {k : Nat} {a : Arrival} (h : enterWith f.body pt.pos k = some a) : Into f pt (some a) :=
  h ▸ into_enter

theorem into_joined {b : SPos} {ss : List Tree} {key : Option Nat} : Into f pt (joinTarget f.body b ss key) :=
  into_between fun a h => resume_between _ _ _ _ _ a h

theorem into_none : Into f pt none := fun _ h => by cases h

theorem lands_lit {pos : SPos} (phase : Nat) (other : phase ≠ 17 ∧ phase ≠ 11 ∧ phase < 20 ∧ phase ≠ 1)
    (own : Finishing phase ∨ phase = 16 → pos = pt.pos) : Lands f.body pt pos phase :=
  ⟨own, other.1, other.2.1, fun le => absurd le (Nat.not_le_of_lt other.2.2.1), fun e => absurd e other.2.2.2⟩

theorem into_lit {pos : SPos} {passed : List Passed} (phase : Nat)
    (other : phase ≠ 17 ∧ phase ≠ 11 ∧ phase < 20 ∧ phase ≠ 1) (own : Finishing phase ∨ phase = 16 → pos = pt.pos) :
    Into f pt (some ((pos, phase), passed)) := fun a h => by
  cases h
  exact lands_lit phase other own

theorem into_again (first : pt.phase = 0 ∨ prodAt f.body pt.pos = some "expr_stmt") :
    Into f pt (some ((pt.pos, 1), [])) := fun a h => by
  cases h
  refine ⟨fun _ => rfl, show (1 : Nat) ≠ 17 by decide, show (1 : Nat) ≠ 11 by decide,
    fun le => absurd (show (20 : Nat) ≤ 1 from le) (by decide),
    fun _ => ?_⟩
  exact first.elim (fun h => .inr (.inr ⟨rfl, h⟩)) fun h => .inr (.inl h)

theorem into_resume {q : Option Arrival} (first : pt.phase = 0 ∨ prodAt f.body pt.pos = some "expr_stmt")
    (into : Into f pt q) :
    Into f pt (q.map (stmtContinuation posInfo f pt.pos)) := by
  intro a h
  obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold stmtContinuation
  split
  · exact into b found
  · exact into_again first _ rfl

theorem into_bind {α : Type} {o : Option α} {g : α → Option Arrival} (h : ∀ x, Into f pt (g x)) :
    Into f pt (o.bind g) := fun a e => by
  obtain ⟨x, _, e⟩ := Option.bind_eq_some_iff.1 e
  exact h x a e

theorem into_mapped {q : Option Arrival} : Into f pt (q.map fun _ => ((pt.pos, discardPhase), [])) := by
  intro a h
  obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact lands_lit 3 (by decide) (by simp [Finishing])

theorem into_or {q : Option Arrival} {r : Unit → Option Arrival} (h : Into f pt q) (h' : Into f pt (r ())) :
    Into f pt (q.orElse r) := by
  cases q with
  | none => exact h'
  | some _ => exact h

theorem lands_through {a : Arrival} (h : Lands f.body pt a.1.1 a.1.2) :
    Lands f.body pt (throughCompletion f.body pt.pos pt.phase a).1.1
      (throughCompletion f.body pt.pos pt.phase a).1.2 := by
  unfold throughCompletion
  split
  · exact lands_lit 12 (by decide) (fun _ => rfl)
  · exact h

theorem into_test {s : Tree} {next : Option Arrival} {k : Nat} (h : Into f pt next) :
    Into f pt (testEdge f.body pt.pos s next k) := by
  unfold testEdge
  split
  · exact into_enter
  · exact h

theorem into_target {s : Tree} {established : List String} {k : Nat} {target : Option Arrival}
    (tests : prodAt f.body pt.pos ≠ some "return_stmt") (h : Into f pt target) :
    Into f pt (testTarget posInfo f pt.pos pt.phase established s k target) := by
  unfold testTarget
  intro a e
  obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.1 e
  dsimp only at eq
  split at eq
  · subst eq
    exact lands_through (h t found)
  · subst eq
    refine ⟨fun _ => rfl, fun e => ?_, fun e => ?_, fun _ => tests, fun e => ?_⟩
    · have e : 20 + k = 17 := e
      omega
    · have e : 20 + k = 11 := e
      omega
    · have e : 20 + k = 1 := e
      omega

/-- A list of edges each of which goes to such a point. -/
abbrev Land (f : SourceFn) (pt : SourcePt) (es : List (SymEdge σ)) : Prop := To (Lands f.body pt) es

theorem land_mk {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} (h : Into f pt q) :
    Land f pt (mkEdge f pt established k q acts call owns) :=
  to_mk fun a e => lands_through (h a e)

theorem land_append {xs ys : List (SymEdge σ)} (h : Land f pt xs) (h' : Land f pt ys) : Land f pt (xs ++ ys) :=
  fun e he => (List.mem_append.1 he).elim (h e) (h' e)

theorem land_map {es : List (SymEdge σ)} (g : SymEdge σ → SymEdge σ) (keeps : ∀ e, (g e).dst = e.dst ∧ (g e).exit = e.exit)
    (h : Land f pt es) : Land f pt (es.map g) := by
  intro e he none'
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  rw [(keeps e0).1]
  exact h e0 he0 ((keeps e0).2 ▸ none')

theorem kind_prod {s : Tree} {d : String} (prod : prodAt f.body pt.pos = some s.prod)
    (h : (testKind? s).getD s.prod = d) (ne : d ≠ "return_stmt") : prodAt f.body pt.pos ≠ some "return_stmt" := by
  rw [prod]
  intro e
  have e : s.prod = "return_stmt" := Option.some.inj e
  have none' : testKind? s = none := by simp [testKind?, valueForm?, e]
  rw [none', Option.getD_none, e] at h
  exact ne h.symm

theorem kind_expr {s : Tree} (prod : prodAt f.body pt.pos = some s.prod)
    (h : (testKind? s).getD s.prod = "expr_stmt") : prodAt f.body pt.pos = some "expr_stmt" := by
  cases kind : testKind? s with
  | none => rw [kind, Option.getD_none] at h; rw [prod, h]
  | some t =>
    rw [kind, Option.getD_some] at h
    rcases testKind_cases kind with e | e <;> rw [e] at h <;> simp at h

set_option maxHeartbeats 2000000 in
theorem stmtEdges_land (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree)
    (rd : ActReads σ) (fuel : Nat) (prod : prodAt f.body pt.pos = some s.prod) :
    Land f pt (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNext : Into f pt next := into_following
  have hEdge : ∀ (k : Nat) q acts call owns, Into f pt q → Land f pt (edge k q acts call owns) :=
    fun _ _ _ _ _ h => land_mk h
  have hWith : ∀ est (k : Nat) q dc after, Into f pt q →
      Land f pt (callEdgeWith est k q dc after) := by
    intro est k q dc after h
    simp only [callEdgeWith]
    split
    · exact land_mk h
    · exact to_nil
  have hCall : ∀ (k : Nat) q dc after, Into f pt q → Land f pt (callEdge k q dc after) :=
    fun k q dc after h => hWith [] k q dc after h
  have hOnEdge : prodAt f.body pt.pos ≠ some "return_stmt" → ∀ est (k : Nat), Into f pt (onEdge est k) := by
    intro tests est k
    simp only [onEdge]
    exact into_target tests (into_test hNext)
  have hBranches : prodAt f.body pt.pos ≠ some "return_stmt" → ∀ acts c, Land f pt (branches acts c) := by
    intro tests acts c
    exact land_append (hEdge _ _ _ _ _ (hOnEdge tests _ _)) (hEdge _ _ _ _ _ (hOnEdge tests _ _))
  have hArms : prodAt f.body pt.pos ≠ some "return_stmt" → ∀ acts after v m, Land f pt (armEdges acts after v m) := by
    intro tests acts after v m
    simp only [armEdges]
    exact to_flat fun _ _ => land_mk (hOnEdge tests _ _)
  have hReturned : ∀ x ∈ returned, Into f pt (some x.1) := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, via, rfl⟩ := hx
    rcases leavesVia_cases via with h | h | h | h | h <;> subst h
    · exact into_lit 13 (by decide) (fun _ => rfl)
    · exact into_lit 14 (by decide) (fun _ => rfl)
    · exact into_lit 9 (by decide) (fun _ => rfl)
    · exact into_lit 4 (by decide) (fun _ => rfl)
    · exact into_lit 12 (by decide) (fun _ => rfl)
  have hEnding : ∀ (k : Nat) acts call, Land f pt (ending k acts call) := by
    intro k acts call e he none1
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    cases none1
  have hReturning : ∀ (k : Nat) acts, Land f pt (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact to_flat fun x hx => hEdge _ _ _ _ _ (hReturned x hx)
  have hReturningCall : ∀ (k : Nat) dc after, Land f pt (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact to_nil
    · exact to_flat fun x hx => hCall _ _ _ _ (hReturned x hx)
  have hObject : ∀ q e name holder after, Into f pt q → Land f pt (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact land_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _ _ h)
      · exact to_nil
    · exact to_nil
  have hStart : ∀ q e, Into f pt q → Land f pt (startEdge q e) := by
    intro q e h
    simp only [startEdge]
    split
    · exact land_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _ _ h)
    · exact to_nil
  have hApart : ∀ es, apart = some es → Land f pt es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact to_nil
        | exact hEdge _ _ _ _ _ hNext
        | split
        | (dsimp only)
    · cases h
  have hDiscarding : ∀ c, Into f pt (discarding c) := by
    intro c
    simp only [discarding]
    cases callOf prm src (.node "expr" [c]) with
    | none => exact into_none
    | some called =>
      obtain ⟨g, args⟩ := called
      show Into f pt ((prm.discarded pt g).bind fun _ => next.map fun _ => ((pt.pos, discardPhase), []))
      cases prm.discarded pt g with
      | none => exact into_none
      | some _ => exact into_mapped
  have resumeInto : pt.phase = 0 ∨ prodAt f.body pt.pos = some "expr_stmt" → Into f pt resume :=
    fun h => into_resume h hNext
  have hAlone : pt.phase = 0 ∨ prodAt f.body pt.pos = some "expr_stmt" → ∀ dc c, Into f pt (alone dc c) := by
    intro h dc c
    simp only [alone]
    split
    · exact into_or (hDiscarding c) (resumeInto h)
    · exact into_lit 15 (by decide) (by simp [Finishing])
    · exact hNext
  have againInto : pt.phase = 0 ∨ prodAt f.body pt.pos = some "expr_stmt" → Into f pt again := into_again
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ (into_test hNext)
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals
    with_reducible repeat' first
      | exact to_nil
      | exact hBranches (kind_prod prod (by first | assumption | (subst_vars; assumption)) (by decide)) _ _
      | exact hArms (kind_prod prod (by first | assumption | (subst_vars; assumption)) (by decide)) _ _ _ _
      | (refine to_flat fun _ _ => hWith _ _ _ _ _
          (hOnEdge (kind_prod prod (by first | assumption | (subst_vars; assumption)) (by decide)) _ _))
      | exact hEnding _ _ _
      | exact hReturning _ _
      | exact hReturningCall _ _ _
      | (refine hEdge _ _ _ _ _ ?_)
      | (refine hCall _ _ _ _ ?_)
      | (refine hObject _ _ _ _ _ ?_)
      | (refine hStart _ _ ?_)
      | exact hNext
      | exact hOnEdge (kind_prod prod (by first | assumption | (subst_vars; assumption)) (by decide)) _ _
      | exact hAlone (.inl (by first | assumption | (subst_vars; assumption))) _ _
      | exact into_enter
      | exact into_none
      | exact resumeInto (.inl (by first | assumption | (subst_vars; assumption)))
      | exact resumeInto (.inr (kind_expr prod (by first | assumption | (subst_vars; assumption))))
      | exact againInto (.inl (by first | assumption | (subst_vars; assumption)))
      | exact againInto (.inr (kind_expr prod (by first | assumption | (subst_vars; assumption))))
      | exact into_lit 2 (by decide) (by simp [Finishing])
      | exact into_lit 3 (by decide) (by simp [Finishing])
      | exact into_lit 5 (by decide) (by simp [Finishing])
      | exact into_lit 6 (by decide) (by simp [Finishing])
      | exact into_lit 8 (by decide) (by simp [Finishing])
      | exact into_lit 13 (by decide) (fun _ => rfl)
      | exact into_lit 15 (by decide) (by simp [Finishing])
      | exact into_lit 16 (by decide) (by simp [Finishing])
      | exact into_following
      | exact into_joined
      | exact into_resume (.inl (by first | assumption | (subst_vars; assumption))) into_following
      | exact into_bind fun _ => into_following
      | exact into_entered (by assumption)
      | exact hApart _ rfl
      | exact hApart _ (by assumption)
      | (refine land_append ?_ ?_)
      | split
      | (dsimp only)

/-! ## The edges of a point -/

/-- Whether the roots of a part move's held values leave with the row at a
phase: the second of the two a statement, or an expression of a list, has. -/
def leavingSlots (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (phase : Nat) : Bool :=
  phase == afterPartMove ||
    ((stmtAt f.body pos).bind fun s => listStage? prm src f.name s.stmt phase).any fun x => x.2.2

/-- The phase at which a statement evaluates its expressions. -/
def evalPhase (f : SourceFn) (pos : SPos) : Nat :=
  if ((stmtAt f.body pos).bind fun s => partMove? (scopeAt f pos) s.stmt).isSome then afterPartMove else 0

theorem stage_next {prm : RowParams} {src : Source} {c : String} {s : Tree} {ph : Nat} {x : List Tree × Nat × Bool}
    (h : listStage? prm src c s ph = some x) :
    x.2.1 = (if ph = 0 then 0 else (ph - 20) / 2) ∧
      ∀ p, 20 ≤ p → listStage? prm src c s p = some (x.1, (p - 20) / 2, (p - 20) % 2 == 1) := by
  rw [listStage_eq] at h
  conv => rhs; intro p _; lhs; rw [listStage_eq]
  split at h
  · next is =>
    dsimp only at h ⊢
    split at h
    · next big =>
      have parts : x.2.1 = (if ph = 0 then 0 else (ph - 20) / 2) ∧ x.1 = s.kids.filter (·.prod == "expr") := by
        split at h
        · next z =>
          cases h
          rw [ite_eq_left z]
          exact ⟨rfl, rfl⟩
        · next z =>
          split at h
          · cases h
            rw [ite_eq_right z]
            exact ⟨rfl, rfl⟩
          · cases h
      refine ⟨parts.1, fun p le => ?_⟩
      rw [ite_eq_left is, ite_eq_left big, ite_eq_right (by omega), ite_eq_left le, parts.2]
    · cases h
  · cases h

theorem stage_return {prm : RowParams} {src : Source} {c : String} {s : Tree} {ph : Nat} {x : List Tree × Nat × Bool}
    (h : listStage? prm src c s ph = some x) : s.prod = "return_stmt" ∧ (ph = 0 ∨ 20 ≤ ph) ∧ (ph = 0 → x.2.2 = false) := by
  rw [listStage_eq] at h
  split at h
  · next is =>
    refine ⟨eq_of_beq is, ?_⟩
    dsimp only at h
    split at h
    · split at h
      · next z =>
        cases h
        exact ⟨.inl z, fun _ => rfl⟩
      · next z =>
        split at h
        · next le => exact ⟨.inr le, fun e => absurd e z⟩
        · cases h
    · cases h
  · cases h

/-- What an edge of a point says of where it goes. -/
structure Arrives (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) (σ : StateSetting) (pos : SPos)
    (phase : Nat) : Prop where
  packing : phase = 17 → ∀ s, stmtAt f.body pos = some s → 2 ≤ (s.stmt.kids.filter (·.prod == "expr")).length
  finishing : Finishing phase → pos = pt.pos
  second : leavingSlots prm src f pos phase = true →
    pos = pt.pos ∧ ∀ m ∈ heldMoves prm src f pos phase, MovesParts σ prm src f pos m
  result : phase = 1 → prodAt f.body pos = some "loop_stmt" ∨ prodAt f.body pos = some "expr_stmt" ∨
    pos = pt.pos ∧ pt.phase = evalPhase f pt.pos

  /-- A return list begins at zero, skips phase 20, and reaches an
  odd list phase only after holding moved operands. -/
  listed : 20 ≤ phase → prodAt f.body pos = some "return_stmt" →
    phase ≠ 20 ∧ (phase % 2 = 1 → heldMoves prm src f pos phase ≠ [])
  /-- Only the statement's own row waits for a join, and no stage of a
  result list does. -/
  joined : phase = 16 → pos = pt.pos ∧
    ∀ s, stmtAt f.body pos = some s → listStage? prm src f.name s.stmt pt.phase = none

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source}

theorem Lands.arrives {pos : SPos} {phase : Nat} {pt' : SourcePt} (h : Lands f.body pt' pos phase)
    (here : pt'.pos = pt.pos) (first : pt'.phase = 0 → pt.phase = evalPhase f pt.pos)
    (unstaged : ∀ s, stmtAt f.body pt.pos = some s → listStage? prm src f.name s.stmt pt.phase = none) :
    Arrives prm src f pt σ pos phase := by
  obtain ⟨own, pack, part, big, one⟩ := h
  refine ⟨fun e => absurd e pack, fun e => (own (.inl e)).trans here, fun leaves => ?_, fun e => ?_,
    fun le kind => absurd kind (big le), fun e => ⟨(own (.inr e)).trans here, fun s hs => ?_⟩⟩
  rotate_right
  · rw [(own (.inr e)).trans here] at hs
    exact unstaged s hs
  · unfold leavingSlots at leaves
    rcases Bool.or_eq_true_iff.1 leaves with e | e
    · exact absurd (eq_of_beq e) part
    · cases found : (stmtAt f.body pos).bind fun s => listStage? prm src f.name s.stmt phase with
      | none =>
        rw [found] at e
        cases e
      | some x =>
        rw [found] at e
        have e : x.2.2 = true := e
        obtain ⟨s, hs, stage⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨is, range, first⟩ := stage_return stage
        rcases range with z | le
        · rw [first z] at e
          cases e
        · exact absurd (by unfold prodAt; rw [hs, Option.map_some, is]) (big le)
  · rcases one e with h | h | ⟨h, z⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h.trans here, first z⟩)

theorem list_arrives {rd : ActReads σ} {fuel : Nat} {s0 : Tree} {x : List Tree × Nat × Bool}
    (hs : stmtAt f.body pt.pos = some s0) (stage : listStage? prm src f.name s0.stmt pt.phase = some x)
    (measure : rd.measure = measured? prm src) (names : rd.names = scopeAt f pt.pos) :
    To (Arrives prm src f pt σ) (listEdges prm sp src f pt rd fuel x.1 x.2.1 x.2.2) := by
  obtain ⟨es, i, second⟩ := x
  obtain ⟨_, next⟩ := stage_next stage
  have packed : ∀ s, stmtAt f.body pt.pos = some s → 2 ≤ (s.stmt.kids.filter (·.prod == "expr")).length := by
    intro s found
    obtain rfl := Option.some.inj (found.symm.trans hs)
    rw [listStage_eq] at stage
    split at stage
    · dsimp only at stage
      split at stage
      · next enough => exact of_decide_eq_true (Bool.and_eq_true_iff.1 enough).1
      · cases stage
    · cases stage
  have after : ∀ a, some ((pt.pos, afterListed es.length i), ([] : List Passed)) = some a →
      Arrives prm src f pt σ (throughCompletion f.body pt.pos pt.phase a).1.1
        (throughCompletion f.body pt.pos pt.phase a).1.2 := by
    intro a h
    cases h
    have away : ∀ p, p ≠ 1 → p ≠ 20 → p ≠ 16 → (20 ≤ p → p % 2 ≠ 1) →
        leavingSlots prm src f pt.pos p = false → Arrives prm src f pt σ pt.pos p :=
      fun p one skip wait even no => ⟨fun _ => packed, fun _ => rfl, fun leaves => (by rw [no] at leaves; cases leaves), fun e => absurd e one,
        fun large _ => ⟨skip, fun odd => absurd odd (even large)⟩, fun e => absurd e wait⟩
    unfold throughCompletion
    split
    · refine away 12 (by decide) (by decide) (by decide) (by decide) ?_
      unfold leavingSlots
      rw [hs, Option.bind_some]
      cases found : listStage? prm src f.name s0.stmt 12 with
      | none => rfl
      | some y =>
        rcases (stage_return found).2.1 with e | e
        · exact absurd e (by decide)
        · exact absurd e (by decide)
    · refine away (afterListed es.length i) ?_ ?_ ?_ ?_ ?_
      · unfold afterListed
        split <;> omega
      · unfold afterListed
        split <;> omega
      · unfold afterListed
        split <;> omega
      · unfold afterListed
        split <;> omega
      · unfold leavingSlots afterListed
        rw [hs, Option.bind_some]
        split
        · rw [next _ (by omega)]
          have ne : ((20 + 2 * (i + 1) == afterPartMove) : Bool) = false := by
            rw [beq_eq_false_iff_ne]
            unfold afterPartMove
            omega
          have even : (((20 + 2 * (i + 1) - 20) % 2 == 1) : Bool) = false := by
            rw [beq_eq_false_iff_ne]
            omega
          rw [ne]
          exact even
        · cases found : listStage? prm src f.name s0.stmt 17 with
          | none => rfl
          | some y =>
            rcases (stage_return found).2.1 with e | e
            · exact absurd e (by decide)
            · exact absurd e (by decide)
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, To (Arrives prm src f pt σ) (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · exact to_mk after
      · exact to_nil
    · split
      · intro e he none'
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact to_mk after e0 he0 none'
      · exact to_nil
    · exact to_nil
    · split
      · exact to_mk after
      · exact to_nil
  split
  · exact to_nil
  · next e he =>
    dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _
    · next m moves =>
      split
      · exact hValue _ _ _
      · split
        · next acts made =>
          refine to_mk fun a h => ?_
          cases h
          unfold throughCompletion
          split
          · refine ⟨fun _ => packed, fun _ => rfl, fun leaves => ?_, fun e => absurd (show (12 : Nat) = 1 from e) (by decide),
              fun le => absurd (show 20 ≤ (12 : Nat) from le) (by decide),
              fun e => absurd (show (12 : Nat) = 16 from e) (by decide)⟩
            exfalso
            unfold leavingSlots at leaves
            rw [hs, Option.bind_some] at leaves
            cases found : listStage? prm src f.name s0.stmt 12 with
            | none =>
              rw [found] at leaves
              cases leaves
            | some y =>
              rcases (stage_return found).2.1 with e | e
              · exact absurd e (by decide)
              · exact absurd e (by decide)
          · refine ⟨fun _ => packed, fun _ => rfl, fun _ => ⟨rfl, fun m' hm' => ?_⟩, fun e => ?_, ?_,
              fun e => absurd (show 20 + 2 * i + 1 = 16 from e) (by omega)⟩
            · have hm' : m' ∈ heldMoves prm src f pt.pos (20 + 2 * i + 1) := hm'
              have here : (20 + 2 * i + 1 - 20) / 2 = i := by omega
              unfold heldMoves at hm'
              rw [hs] at hm'
              dsimp only at hm'
              rw [next _ (by omega), here] at hm'
              dsimp only at hm'
              simp only [he, Option.bind_some, listedItem, ← names, moves] at hm'
              cases List.mem_singleton.1 hm'
              intro x hx
              exact acts_parts measure (fun _ => by rw [names]) made
                (listedKey i x.1, x.2) (List.mem_map.mpr ⟨x, hx, rfl⟩)
            · have e : 20 + 2 * i + 1 = 1 := e
              omega
            · change 20 ≤ 20 + 2 * i + 1 → prodAt f.body pt.pos = some "return_stmt" →
                20 + 2 * i + 1 ≠ 20 ∧ (_ → heldMoves prm src f pt.pos (20 + 2 * i + 1) ≠ [])
              refine fun _ _ => ⟨by omega, fun _ => ?_⟩
              have here : (20 + 2 * i + 1 - 20) / 2 = i := by omega
              unfold heldMoves
              rw [hs]
              dsimp only
              rw [next _ (by omega), here]
              dsimp only
              simp only [he, Option.bind_some, listedItem, ← names, moves, Option.toList_some]
              exact List.cons_ne_nil _ _
        · exact to_nil

/-- Each edge of a point that goes to a point of the machine arrives at a
second row only from the first, and at phase 1 of a statement only from where
it evaluates its expressions, or at a statement that takes nothing there. -/
theorem symEdges_land (prm : RowParams) (sp : SourceStateParams σ) (src : Source) :
    To (Arrives prm src f pt σ) (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact to_nil
  · next s0 hs =>
    dsimp only
    have prod : prodAt f.body pt.pos = some s0.stmt.prod := by simp [prodAt, hs]
    split
    · next es i second stage => exact list_arrives (x := (es, i, second)) hs stage rfl rfl
    · next staged =>
      have unstaged : ∀ s, stmtAt f.body pt.pos = some s → listStage? prm src f.name s.stmt pt.phase = none := by
        intro s found
        obtain rfl := Option.some.inj (hs.symm.trans found)
        exact Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
      split
      · next none_ =>
        intro e he none'
        refine (stmtEdges_land prm sp src s0.stmt _ _ prod e he none').arrives rfl (fun z => ?_) unstaged
        unfold evalPhase
        have noStage := unstaged s0 hs
        rw [z, listStage?] at noStage
        cases h : stagedList? prm src f.name s0.stmt with
        | some es => rw [h] at noStage; cases noStage
        | none =>
          rw [statementMove?, h] at none_
          change partMove? (scopeAt f pt.pos) s0.stmt = none at none_
          rw [hs, Option.bind_some, none_, z]
          rfl
      · next m moves =>
        have same : m.stmt.prod = s0.stmt.prod := partMove_prod (statementMove_some moves)
        have prod' : prodAt f.body pt.pos = some m.stmt.prod := prod.trans (congrArg some same.symm)
        have phase : evalPhase f pt.pos = afterPartMove := by
          unfold evalPhase
          rw [hs, Option.bind_some, statementMove_some moves]
          rfl
        split
        · next first =>
          split
          · next acts made =>
            intro e he _
            cases List.mem_singleton.1 he
            refine ⟨fun e => absurd (show (11 : Nat) = 17 from e) (by decide), fun _ => rfl,
              fun _ => ⟨rfl, fun m' hm' => ?_⟩, fun e => absurd (show (11 : Nat) = 1 from e) (by decide),
              fun le => absurd (show 20 ≤ (11 : Nat) from le) (by decide),
              fun e => absurd (show (11 : Nat) = 16 from e) (by decide)⟩
            have hm' : m' ∈ heldMoves prm src f pt.pos 11 := hm'
            unfold heldMoves at hm'
            rw [hs] at hm'
            dsimp only at hm'
            cases found : listStage? prm src f.name s0.stmt 11 with
            | some y =>
              rcases (stage_return found).2.1 with e | e
              · exact absurd e (by decide)
              · exact absurd e (by decide)
            | none =>
              rw [found] at hm'
              dsimp only at hm'
              rw [moves] at hm'
              cases List.mem_singleton.1 hm'
              exact acts_parts rfl (fun _ => rfl) made
          · exact to_nil
        · next first =>
          split
          · next second =>
            intro e he none'
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
            have at_ : e0.exit = none := by
              split at none' <;> exact none'
            have := (stmtEdges_land (pt := { pt with phase := 0 }) prm sp src m.stmt _ _ prod' e0 he0 at_).arrives
              (prm := prm) (src := src) (σ := σ) (pt := pt) rfl
              (fun _ => (eq_of_beq second).trans phase.symm) unstaged
            split <;> exact this
          · intro e he none'
            refine (stmtEdges_land prm sp src m.stmt _ _ prod' e he none').arrives rfl (fun z => ?_) unstaged
            rw [z] at first
            exact absurd rfl first

end Kernel.DescribeProof.RootTypes
