module

public import Whitefoot.DescribeProof.ClauseReads.Joined
public import Whitefoot.DescribeProof.DeclaredCalls

/-!
# A call is given its callee's declaration (part L8)

Each call on an edge of the symbolic code has the contract and context
of the declaration selected for that call, including a linked instance
(`symEdges_declared`). So is each continuation's (`continuation_declared`), and
what its clauses read can be compared with what chapter 9's boundary of that
function reads.
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open DescribeProof.Formed
open DescribeProof.CallEdges (declared_of declared_tail)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}

/-! ## The calls an edge can make -/

/-- What a call is given is a declared function's. -/
def DeclaredInfo (sp : SourceStateParams σ) (info : CallInfo σ) : Prop :=
  ∃ d, sp.declared info.callee = some d ∧ info.contract = d.contract ∧ info.ctx = d.ctx ∧
    info.resultTy = d.resultTy

/-- Each call the edges make is given a declared function's contract. -/
def Declares (sp : SourceStateParams σ) (es : List (SymEdge σ)) : Prop :=
  ∀ e ∈ es, ∀ c, e.call = some c → DeclaredInfo sp c.info

private theorem declared_bind {caller : String} {o : Option Tree} {g : Tree → Tree} {dc : DeclaredCall σ}
    (h : (o.bind fun c => declaredCall? prm sp src caller (g c)) = some dc) : sp.declared dc.callee = some dc.decl := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  exact declared_of h

private theorem given_declared {value : String → Tree → Option (List (Act σ) × String)} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) (declared : sp.declared dc.callee = some dc.decl) :
    DeclaredInfo sp info := by
  unfold callInfoBy at h
  obtain ⟨parts, _, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  exact ⟨dc.decl, declared, rfl, rfl, rfl⟩

private theorem guard_given {rd : ActReads σ} {fuel : Nat} {caller : String} {o : Option Tree} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info))
    (bound : o.bind (declaredCall? prm sp src caller) = some dc) : DeclaredInfo sp info :=
  given_declared h (declared_bind (g := id) bound)

private theorem update_declared {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
    {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put))
    (declared : sp.declared dc.callee = some dc.decl) : DeclaredInfo sp info := by
  unfold updateActs at h
  obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨pair, made, h⟩ := Option.bind_eq_some_iff.1 h
    first
      | (cases made; done)
      | (obtain ⟨take, put'⟩ := pair
         obtain ⟨⟨acts', info'⟩, given, h⟩ := Option.bind_eq_some_iff.1 h
         have h : some (acts', info', put') = some (acts, info, put) := h
         cases h
         exact given_declared given declared)

private theorem start_declared {rd : ActReads σ} {fuel : Nat} {caller : String} {e : Tree} {launch : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : DeclaredInfo sp info := by
  unfold startCall at h
  obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨decl, declared, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨acts', info'⟩, given, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  have h : some (acts', info') = some (acts, info) := h
  cases h
  exact given_declared given declared

/-! ## Lists of edges -/

private theorem declares_nil : Declares sp ([] : List (SymEdge σ)) := fun _ h => by cases h

private theorem declares_append {a b : List (SymEdge σ)} (ha : Declares sp a) (hb : Declares sp b) :
    Declares sp (a ++ b) :=
  fun e he => (List.mem_append.1 he).elim (ha e) (hb e)

private theorem declares_flat {α : Type} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Declares sp (g x)) :
    Declares sp (l.flatMap g) := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  exact h x hx e he

private theorem declares_map {es : List (SymEdge σ)} (g : SymEdge σ → SymEdge σ) (same : ∀ e, (g e).call = e.call)
    (h : Declares sp es) : Declares sp (es.map g) := by
  intro e he c called
  obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
  exact h e0 mem c ((same e0).symm.trans called)

private theorem declares_mk {f : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)}
    (h : ∀ c, call = some c → DeclaredInfo sp c.info) : Declares sp (mkEdge f pt established k q acts call owns) := by
  intro e he c called
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  cases call with
  | none => cases called
  | some c0 =>
    cases called
    exact h c0 rfl

private theorem no_call : ∀ c : SymCall σ, (none : Option (SymCall σ)) = some c → DeclaredInfo sp c.info :=
  fun _ h => by cases h

/-! ## The edges of a point -/

set_option maxHeartbeats 2000000 in
private theorem stmtEdges_declared (f : SourceFn) (pt : SourcePt) (s : Tree) (rd : ActReads σ) (fuel : Nat) :
    Declares sp (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts owns, Declares sp (edge k q acts none owns) :=
    fun _ _ _ _ => declares_mk no_call
  have hGiven : ∀ (k : Nat) q acts (c : SymCall σ) owns, DeclaredInfo sp c.info →
      Declares sp (edge k q acts (some c) owns) :=
    fun _ _ _ _ _ h => declares_mk fun _ eq => by cases eq; exact h
  have hWith : ∀ est (k : Nat) q (dc : DeclaredCall σ) after, sp.declared dc.callee = some dc.decl →
      Declares sp (callEdgeWith est k q dc after) := by
    intro est k q dc after declared
    simp only [callEdgeWith]
    split
    · rename_i given
      exact declares_mk fun _ eq => by cases eq; exact given_declared given declared
    · exact declares_nil
  have hCall : ∀ (k : Nat) q (dc : DeclaredCall σ) after, sp.declared dc.callee = some dc.decl →
      Declares sp (callEdge k q dc after) :=
    hWith []
  have hBranches : ∀ acts c, Declares sp (branches acts c) :=
    fun _ _ => declares_append (hEdge _ _ _ _) (hEdge _ _ _ _)
  have hArms : ∀ acts after v m, Declares sp (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    refine declares_flat fun x _ => ?_
    obtain ⟨⟨_, _⟩, _⟩ := x
    exact declares_mk no_call
  have hEnding : ∀ (k : Nat) acts (call : Option (SymCall σ)), (∀ c, call = some c → DeclaredInfo sp c.info) →
      Declares sp (ending k acts call) := by
    intro k acts call h e he c called
    simp only [ending, List.mem_map] at he
    obtain ⟨x, _, rfl⟩ := he
    exact h c called
  have hReturning : ∀ (k : Nat) acts, Declares sp (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _ _ no_call
    · refine declares_flat fun x _ => ?_
      obtain ⟨_, _⟩ := x
      exact hEdge _ _ _ _
  have hReturningCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, sp.declared dc.callee = some dc.decl →
      Declares sp (returningCall k dc after) := by
    intro k dc after declared
    simp only [returningCall]
    split
    · split
      · rename_i given
        exact hEnding _ _ _ fun _ eq => by cases eq; exact given_declared given declared
      · exact declares_nil
    · refine declares_flat fun x _ => ?_
      obtain ⟨_, _⟩ := x
      exact hCall _ _ _ _ declared
  have hObject : ∀ q e name holder after, Declares sp (objectEdge q e name holder after) := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · exact declares_map _ (fun _ => rfl) (hEdge _ _ _ _)
      · exact declares_nil
    · exact declares_nil
  have hStart : ∀ q e, Declares sp (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact declares_map _ (fun _ => rfl) (hEdge _ _ _ _)
    · exact declares_nil
  have hApart : ∀ es, apart = some es → Declares sp es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact declares_nil
        | exact hEdge _ _ _ _
        | split
        | (dsimp only)
    · cases h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _
  rw [ite_eq_right leaving]
  clear leaving
  generalize (testKind? s).getD s.prod = d
  generalize pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    with_reducible repeat' first
      | exact declares_nil
      | exact hEdge _ _ _ _
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | exact hEnding _ _ _ no_call
      | exact hReturning _ _
      | exact hObject _ _ _ _ _
      | exact hStart _ _
      | exact hApart _ rfl
      | exact hCall _ _ _ _ (declared_of (by assumption))
      | exact hCall _ _ _ _ (declared_bind (by assumption))
      | exact hGiven _ _ _ _ _ (guard_given (by assumption) (by assumption))
      | exact hReturningCall _ _ _ (declared_of (by assumption))
      | exact hReturningCall _ _ _ (declared_tail (by assumption)).1
      | exact hGiven _ _ _ _ _ (update_declared (by assumption) (declared_of (by assumption)))
      | exact hGiven _ _ _ _ _ (start_declared (by assumption))
      | (refine declares_append ?_ ?_)
      | (refine declares_flat fun x _ => ?_
         obtain ⟨⟨_, _⟩, _⟩ := x
         exact hWith _ _ _ _ _ (declared_of (by assumption)))
      | split
      | (dsimp only)

private theorem listEdges_declared (f : SourceFn) (pt : SourcePt) (rd : ActReads σ) (fuel : Nat) (es : List Tree)
    (i : Nat) (second : Bool) : Declares sp (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Declares sp (value rd e leaves) := by
    intro rd e leaves
    simp only [value]
    split
    · split
      · rename_i given
        exact declares_mk fun _ eq => by
          cases eq
          exact given_declared given (declared_of (by assumption))
      · exact declares_nil
    · split
      · exact declares_map _ (fun _ => rfl) (declares_mk no_call)
      · exact declares_nil
    · exact declares_nil
    · split
      · exact declares_mk no_call
      · exact declares_nil
  split
  · exact declares_nil
  · split
    · exact hValue _ _ _
    · split
      · exact hValue _ _ _
      · split
        · exact declares_mk no_call
        · exact declares_nil

/-- Each call an edge of a point makes is given a declared function's contract
and context. -/
theorem symEdges_declared (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) : Declares sp (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact declares_nil
  · dsimp only
    split
    · exact listEdges_declared _ _ _ _ _ _ _
    · split
      · exact stmtEdges_declared _ _ _ _ _
      · split
        · split
          · intro e he c called
            rw [List.mem_singleton.1 he] at called
            cases called
          · exact declares_nil
        · split
          · intro e he c called
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            have inner := stmtEdges_declared (prm := prm) (sp := sp) (src := src) _ _ _ _ _ e0 mem
            cases h0 : e0.call with
            | none =>
              simp only [h0] at called
              cases called
            | some c0 =>
              simp only [h0] at called
              cases called
              exact inner c0 h0
          · exact stmtEdges_declared _ _ _ _ _

variable {R : Reader} {src : SourceProgram}

/-- What a continuation of a source's code is given is the contract,
context and result type its callee is declared with. -/
theorem continuation_declared (reads : R.Reads src) {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) :
    DeclaredInfo (R.stateParams src) info := by
  obtain ⟨f, _, e, c, here, called, rfl, _⟩ := continuation_edge reads into
  exact symEdges_declared _ _ _ f _ e here c called

end ClauseReads
end Kernel
