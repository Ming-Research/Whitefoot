module

public import Whitefoot.DescribeProof.Formed.Edges

/-!
# The edges to a statement's third phase (part L8, #2024)

An edge goes to the third phase of a counted loop, its update, or to that of
its own statement: a call statement's, which releases the results no name takes
(`discardPhase`). So where such an edge arrives at a call statement, the edge
starts there (`symEdges_third`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

/-- A third phase is of the statement at `pos`, or of a counted loop. -/
def Third (body : List Tree) (pos p : SPos) (phase : Nat) : Prop :=
  phase = 3 → p = pos ∨ prodAt body p = some "for_stmt"

/-- Where a walk goes is as `Third` says. -/
def ThirdTo (f : SourceFn) (pt : SourcePt) (q : Option Arrival) : Prop :=
  ∀ a, q = some a → Third f.body pt.pos a.1.1 a.1.2

/-- A walk through blocks arrives at the third phase of counted loops alone. -/
theorem resume_third (body : List Tree) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival),
    resumeCore body fuel here b i = some a → a.1.2 = 3 → prodAt body a.1.1 = some "for_stmt"
  | 0, _, _, _, _, h, _ => by simp [resumeCore] at h
  | fuel + 1, here, b, i, a, h, three => by
    cases block : blockAt body b with
    | none => simp [resumeCore, block] at h
    | some ss =>
      rcases resume_step block h with ⟨_, _, phase⟩ | ⟨_, _, _, rest⟩
      · omega
      · rcases rest with ⟨_, eq⟩ | ⟨_, _, r, inner, eq⟩ | ⟨prod, eq⟩ | ⟨_, eq⟩ | ⟨_, r, inner, eq⟩
        · rw [eq] at three
          simp at three
        · rw [← eq] at three ⊢
          exact resume_third body fuel _ _ _ r inner three
        · rw [eq]
          exact prod
        · rw [eq] at three
          simp at three
        · rw [← eq] at three ⊢
          exact resume_third body fuel _ _ _ r inner three

theorem third_none : ThirdTo f pt none := fun _ h => by cases h

theorem third_own {phase : Nat} {passed : List Passed} : ThirdTo f pt (some ((pt.pos, phase), passed)) :=
  fun _ h _ => by
    cases h
    exact .inl rfl

theorem third_other {q : SPos} {phase : Nat} {passed : List Passed} (ne : phase ≠ 3) :
    ThirdTo f pt (some ((q, phase), passed)) := fun _ h three => by
  cases h
  exact absurd three ne

theorem third_after {q : SPos} : ThirdTo f pt (followingWith f.body q) :=
  fun a h three => .inr (resume_third _ _ _ _ _ a h three)

theorem third_into {q : SPos} {k : Nat} : ThirdTo f pt (enterWith f.body q k) :=
  fun a h three => .inr (resume_third _ _ _ _ _ a h three)

theorem third_entered {q : SPos} {k : Nat} {a : Arrival} (h : enterWith f.body q k = some a) :
    ThirdTo f pt (some a) := h ▸ third_into

theorem third_joined {b : SPos} {ss : List Tree} {key : Option Nat} : ThirdTo f pt (joinTarget f.body b ss key) :=
  fun a h three => .inr (resume_third _ _ _ _ _ a h three)

theorem third_update {q : SPos} (h : ((stmtAt f.body q).map (·.stmt.prod) == some "for_stmt") = true) :
    ThirdTo f pt (some ((q, 3), [])) := fun _ eq _ => by
  cases eq
  exact .inr (beq_iff_eq.1 h)

theorem third_or {q : Option Arrival} {r : Unit → Option Arrival} (h : ThirdTo f pt q) (h' : ThirdTo f pt (r ())) :
    ThirdTo f pt (q.orElse r) := by
  cases q with
  | none => exact h'
  | some _ => exact h

theorem third_resume {q : Option Arrival} (h : ThirdTo f pt q) :
    ThirdTo f pt (q.map (stmtContinuation posInfo f pt.pos)) := by
  intro a eq
  obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.1 eq
  unfold stmtContinuation at eq
  split at eq
  · subst eq
    exact h t found
  · subst eq
    exact fun _ => .inl rfl

theorem third_delivered : ThirdTo f pt ((enclosingInit f.body pt.pos).bind fun (q, _) => followingWith f.body q) := by
  intro a h
  obtain ⟨⟨q, x⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  exact third_after a h

theorem third_through {a : Arrival} {phase : Nat} (h : Third f.body pt.pos a.1.1 a.1.2) :
    Third f.body pt.pos (throughCompletion f.body pt.pos phase a).1.1
      (throughCompletion f.body pt.pos phase a).1.2 := by
  unfold throughCompletion
  split
  · exact fun _ => .inl rfl
  · exact h

theorem third_target {s : Tree} {established : List String} {k : Nat} {target : Option Arrival}
    (h : ThirdTo f pt target) :
    ThirdTo f pt (testTarget posInfo f pt.pos pt.phase established s k target) := by
  unfold testTarget
  cases target with
  | none => exact third_none
  | some t =>
    intro a eq
    simp only [Option.map_some, Option.some.injEq] at eq
    split at eq
    · rw [← eq]
      exact third_through (h t rfl)
    · rw [← eq]
      exact fun _ => .inl rfl

theorem third_mk {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} (h : ThirdTo f pt q) :
    To (Third f.body pt.pos) (mkEdge f pt established k q acts call owns) :=
  to_mk fun a eq => third_through (h a eq)

theorem to_append {T : SPos → Nat → Prop} {xs ys : List (SymEdge σ)} (h : To T xs) (h' : To T ys) : To T (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem to_map {T : SPos → Nat → Prop} {xs : List (SymEdge σ)} (g : SymEdge σ → SymEdge σ)
    (kept : ∀ e, (g e).exit = e.exit ∧ (g e).dst = e.dst) (h : To T xs) : To T (xs.map g) := by
  intro e mem none_
  obtain ⟨e0, inner, rfl⟩ := List.mem_map.1 mem
  rw [(kept e0).2]
  exact h e0 inner ((kept e0).1.symm.trans none_)

set_option maxHeartbeats 2000000 in
theorem stmtEdges_third (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) : To (Third f.body pt.pos) (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts call owns, ThirdTo f pt q → To (Third f.body pt.pos) (edge k q acts call owns) :=
    fun _ _ _ _ _ h => third_mk h
  have hWith : ∀ est (k : Nat) q dc after, ThirdTo f pt q →
      To (Third f.body pt.pos) (callEdgeWith est k q dc after) := by
    intro est k q dc after h
    simp only [callEdgeWith]
    split
    · exact third_mk h
    · exact to_nil
  have hCall : ∀ (k : Nat) q dc after, ThirdTo f pt q →
      To (Third f.body pt.pos) (callEdge k q dc after) :=
    fun k q dc after h => hWith [] k q dc after h
  have hNext : ThirdTo f pt next := third_after
  have hResume : ThirdTo f pt resume := third_resume hNext
  have hAgain : ThirdTo f pt again := third_own
  have hTest : ∀ k : Nat, ThirdTo f pt (testEdge f.body pt.pos s next k) := by
    intro k
    unfold testEdge
    split
    · exact third_into
    · exact hNext
  have hOnEdge : ∀ est (k : Nat), ThirdTo f pt (onEdge est k) := by
    intro est k
    exact third_target (hTest k)
  have hBranches : ∀ acts c, To (Third f.body pt.pos) (branches acts c) := by
    intro acts c
    exact to_append (hEdge _ _ _ _ _ (hOnEdge _ _)) (hEdge _ _ _ _ _ (hOnEdge _ _))
  have hArms : ∀ acts after v m, To (Third f.body pt.pos) (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact to_flat fun ⟨⟨_, _⟩, _⟩ _ => third_mk (hOnEdge _ _)
  have hReturned : ∀ x ∈ returned, ThirdTo f pt (some x.1) := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, _, rfl⟩ := hx
    exact third_own
  have hEnding : ∀ (k : Nat) acts call, To (Third f.body pt.pos) (ending k acts call) := by
    intro k acts call e he none1
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    cases none1
  have hReturning : ∀ (k : Nat) acts, To (Third f.body pt.pos) (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _
    · exact to_flat fun x hx => hEdge _ _ _ _ _ (hReturned x hx)
  have hReturningCall : ∀ (k : Nat) dc after,
      To (Third f.body pt.pos) (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _
      · exact to_nil
    · exact to_flat fun x hx => hCall _ _ _ _ (hReturned x hx)
  have hObject : ∀ q e name holder after, ThirdTo f pt q →
      To (Third f.body pt.pos) (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact to_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _ _ h)
      · exact to_nil
    · exact to_nil
  have hStart : ∀ q e, ThirdTo f pt q → To (Third f.body pt.pos) (startEdge q e) := by
    intro q e h
    simp only [startEdge]
    split
    · exact to_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _ _ h)
    · exact to_nil
  have hApart : ∀ es, apart = some es → To (Third f.body pt.pos) es := by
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
  have hDiscarding : ∀ c, ThirdTo f pt (discarding c) := by
    intro c a h
    simp only [discarding] at h
    obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
    subst eq
    exact fun _ => .inl rfl
  have hAlone : ∀ dc c, ThirdTo f pt (alone dc c) := by
    intro dc c
    simp only [alone]
    split
    · exact third_or (hDiscarding c) hResume
    · exact third_other (by decide)
    · exact hNext
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ (hTest _)
  rw [ite_eq_right leaving]
  clear leaving
  generalize (testKind? s).getD s.prod = d
  generalize pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    with_reducible repeat' first
      | exact to_nil
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | (refine to_flat fun ⟨⟨_, _⟩, _⟩ _ => hWith _ _ _ _ _ (hOnEdge _ _))
      | (refine to_append ?_ ?_)
      | exact hEnding _ _ _
      | exact hReturning _ _
      | exact hReturningCall _ _ _
      | (refine hEdge _ _ _ _ _ ?_)
      | (refine hCall _ _ _ _ ?_)
      | (refine hObject _ _ _ _ _ ?_)
      | (refine hStart _ _ ?_)
      | exact hNext
      | exact hResume
      | exact hAgain
      | exact hOnEdge _ _
      | exact hAlone _ _
      | exact third_none
      | exact third_own
      | exact third_other (by decide)
      | exact third_into
      | exact third_entered (by assumption)
      | exact third_after
      | exact third_joined
      | exact third_update (by assumption)
      | exact third_resume third_after
      | exact third_delivered
      | exact hApart _ rfl
      | split
      | (dsimp only)

theorem listEdges_third (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ) (fuel : Nat)
    (es : List Tree) (i : Nat) (second : Bool) :
    To (Third f.body pt.pos) (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, To (Third f.body pt.pos) (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · exact third_mk third_own
      · exact to_nil
    · split
      · exact to_map _ (fun _ => ⟨rfl, rfl⟩) (third_mk third_own)
      · exact to_nil
    · exact to_nil
    · split
      · exact third_mk third_own
      · exact to_nil
  split
  · exact to_nil
  · dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact third_mk third_own
        · exact to_nil

/-- An edge arrives at the third phase of its own statement or of a counted
loop. -/
theorem symEdges_third (prm : RowParams) (sp : SourceStateParams σ) (src : Source) :
    To (Third f.body pt.pos) (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact to_nil
  · dsimp only
    split
    · exact listEdges_third _ _ _ _ _ _ _ _
    · split
      · exact stmtEdges_third _ _ _ _ _ _
      · split
        · split
          · intro e he _
            rw [List.mem_singleton.1 he]
            exact fun _ => .inl rfl
          · exact to_nil
        · split
          · refine to_map _ (fun e => ?_) (stmtEdges_third (pt := { pt with phase := 0 }) _ _ _ _ _ _)
            cases e.call <;> simp
          · exact stmtEdges_third _ _ _ _ _ _

end Kernel.DescribeProof.Formed
