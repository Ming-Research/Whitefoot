module

public import Whitefoot.DescribeProof.ClauseReads.Joined
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.InPlaceCalls

/-!
# The acts before a call evaluate its arguments (#2136)

A call's continuation starts from the state after the acts that evaluate its
arguments, which read values and move values out and do nothing else to the
store (`ArgumentActs`). `stmtEdges_read` says so of each edge of a statement's row
that makes a call, and `call_operands` of each continuation the symbolic code
has.
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pt : SourcePt} {rd : ActReads σ} {acts : List (Act σ)} {info : CallInfo σ} {result site : String}

/-- Each reference operand has a producing act on this very edge. -/
def Evaluated (acts : List (Act σ)) (info : CallInfo σ) : Prop :=
  ArgumentActs acts ∧ ∀ x r, (x, r) ∈ info.refs → GivesValue acts r

/-- The acts of each edge that makes a call are its arguments' evaluation. -/
def CallsRead (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, ∀ c, e.call = some c → Evaluated e.acts c.info

theorem reads_nil : CallsRead ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem reads_both {xs ys : List (SymEdge σ)} (h : CallsRead xs) (h' : CallsRead ys) : CallsRead (xs ++ ys) :=
  fun e he => (List.mem_append.1 he).elim (h e) (h' e)

theorem reads_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x, CallsRead (F x)) :
    CallsRead (l.flatMap F) := fun e he => by
  obtain ⟨x, _, he⟩ := List.mem_flatMap.1 he
  exact each x e he

theorem reads_map {es : List (SymEdge σ)} (F : SymEdge σ → SymEdge σ) (same : ∀ e, (F e).call = e.call ∧ (F e).acts = e.acts)
    (h : CallsRead es) : CallsRead (es.map F) := fun e he c called => by
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  rw [(same e0).2]
  exact h e0 he0 c ((same e0).1.symm.trans called)

theorem made_reads {established : List String} {k : Nat} {q : Option Arrival} {call : Option (SymCall σ)}
    {owns : List (String × String)} (h : ∀ c, call = some c → Evaluated acts c.info) :
    CallsRead (mkEdge f pt established k q acts call owns) := by
  intro e he c called
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  cases call with
  | none =>
    have called : (none : Option (SymCall σ)) = some c := called
    cases called
  | some c' =>
    cases called
    exact h c' rfl

/-! ## What a call is given -/

theorem given_evaluated {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : Evaluated acts info :=
  call_evaluates (atoms_evaluate rd fuel) h

theorem update_evaluated {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String} {ver : String}
    {put : Act σ} (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : Evaluated acts info := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  have found := (argument_walks rd fuel).place _ _ _ hp
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, put'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases made
  all_goals
    obtain ⟨⟨acts', info'⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact call_evaluates (update_evaluates found rfl rfl) called

theorem given_operands {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : ArgumentActs acts :=
  (given_evaluated h).1

theorem update_operands {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String}
    {ver : String} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : ArgumentActs acts :=
  (update_evaluated h).1

/-! ## The edges of a point -/

set_option maxHeartbeats 4000000 in
theorem stmtEdges_read (s : Tree) (fuel : Nat) : CallsRead (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts owns, CallsRead (edge k q acts none owns) :=
    fun _ _ _ _ => made_reads fun _ h => by cases h
  have hJoin : ∀ (k : Nat) q (call : SymCall σ) owns, call.info.refs = [] →
      CallsRead (edge k q [] (some call) owns) :=
    fun _ _ _ _ empty => made_reads fun _ eq => by
      cases eq
      exact ⟨argument_nil, fun x r mem => by rw [empty] at mem; cases mem⟩
  have hUpdate : ∀ (k : Nat) q dc param place acts info put owns,
      updateActs rd fuel dc param place nm (nm0 "result") (nm0 "call") (nm "written") = some (acts, info, put) →
      CallsRead (edge k q acts (some { info, after := [put] }) owns) :=
    fun _ _ _ _ _ _ _ _ _ h => made_reads fun _ eq => by cases eq; exact update_evaluated h
  have hWith : ∀ est (k : Nat) q dc after, CallsRead (callEdgeWith est k q dc after) := by
    intro est k q dc after
    simp only [callEdgeWith]
    split
    · next made => exact made_reads fun _ eq => by cases eq; exact given_evaluated made
    · exact reads_nil
  have hCall : ∀ (k : Nat) q dc after, CallsRead (callEdge k q dc after) := hWith []
  have hBranches : ∀ acts c, CallsRead (branches acts c) := fun _ _ => reads_both (hEdge _ _ _ _) (hEdge _ _ _ _)
  have hArms : ∀ acts after v m, CallsRead (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    exact reads_flat fun ⟨⟨_, _⟩, _⟩ => made_reads fun _ h => by cases h
  have hEnding : ∀ (k : Nat) acts (call : Option (SymCall σ)), (∀ c, call = some c → Evaluated acts c.info) → CallsRead (ending k acts call) := by
    intro k acts call h e he c called
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    exact h c called
  have hReturning : ∀ (k : Nat) acts, CallsRead (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _ fun _ h => by cases h
    · exact reads_flat fun ⟨_, _⟩ => hEdge _ _ _ _
  have hReturningCall : ∀ (k : Nat) dc after, CallsRead (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · next made => exact hEnding _ _ _ fun _ eq => by cases eq; exact given_evaluated made
      · exact reads_nil
    · exact reads_flat fun ⟨_, _⟩ => hCall _ _ _ _
  have hObject : ∀ q e name holder after, CallsRead (objectEdge q e name holder after) := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · exact reads_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _)
      · exact reads_nil
    · exact reads_nil
  have hStart : ∀ q e, CallsRead (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact reads_map _ (fun _ => ⟨rfl, rfl⟩) (hEdge _ _ _ _)
    · exact reads_nil
  have hApart : ∀ es, apart = some es → CallsRead es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact reads_nil
        | exact hEdge _ _ _ _
        | split
        | (dsimp only)
    · cases h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  split
  · exact hEdge _ _ _ _
  generalize (testKind? s).getD s.prod = d
  generalize pt.phase = phase
  split
  all_goals
    with_reducible repeat' first
      | exact reads_nil
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | (refine reads_flat fun _ => hWith _ _ _ _ _)
      | exact hEnding _ _ _ fun _ h => by cases h
      | exact hReturning _ _
      | exact hReturningCall _ _ _
      | exact hEdge _ _ _ _
      | exact hUpdate _ _ _ _ _ _ _ _ _ (by assumption)
      | exact hJoin _ _ _ _ (ClauseReads.startCall_refs (by assumption))
      | exact hCall _ _ _ _
      | exact hObject _ _ _ _ _
      | exact hStart _ _
      | exact hApart _ rfl
      | exact hApart _ (by assumption)
      | (refine reads_both ?_ ?_)
      | split
      | (dsimp only)

theorem listEdges_read (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    CallsRead (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, CallsRead (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · next made => exact made_reads fun _ eq => by cases eq; exact given_evaluated made
      · exact reads_nil
    · split
      · exact reads_map _ (fun _ => ⟨rfl, rfl⟩) (made_reads fun _ h => by cases h)
      · exact reads_nil
    · exact reads_nil
    · split
      · exact made_reads fun _ h => by cases h
      · exact reads_nil
  split
  · exact reads_nil
  · dsimp only [listedItem]
    split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact made_reads fun _ h => by cases h
        · exact reads_nil

theorem symEdges_read : CallsRead (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact reads_nil
  · dsimp only
    split
    · exact listEdges_read _ _ _ _
    · split
      · exact stmtEdges_read _ _
      · split
        · split
          · intro e he c called
            cases List.mem_singleton.1 he
            cases called
          · exact reads_nil
        · split
          · intro e he c called
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
            cases at_ : e0.call with
            | none =>
              rw [at_] at called
              cases called
            | some c0 =>
              have := stmtEdges_read _ _ e0 he0 c0 at_
              rw [at_] at called
              cases called
              exact this
          · exact stmtEdges_read _ _

/-! ## The continuations of the code -/

/-- The acts before each call of the code only read values and move values
out. -/
theorem call_evaluated {R : Reader} {src : SourceProgram} (reads : R.Reads src) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) : Evaluated before info := by
  obtain ⟨_, _, e, he, _, acts, c, called, rfl⟩ := InPlaceCalls.continuation_edge reads into
  rw [acts]
  exact symEdges_read e (edge_from he).1 c called

theorem call_operands {R : Reader} {src : SourceProgram} (reads : R.Reads src) {q p : SPt}
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) : ArgumentActs before :=
  (call_evaluated reads into).1

end Kernel.WaysKept
