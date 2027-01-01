module

public import Whitefoot.DescribeProof.Forms.ResultOrigin

/-!
# The result taken by an assignment (#2124)

For an ordinary assignment, reaching the second row means the first
row entered a call or made a handle. The other edges go straight to the
next statement. The assignment that updates a place in a call has its
own continuation and does not take a result there.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof
open DescribeProof.Formed (prodAt live_edge edge_at stays_here)
open DescribeProof.RootTypes (evalPhase takenName)

namespace SlotOrigin

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

def Sends (pt : SourcePt) (edges : List (SymEdge σ)) : Prop :=
  ∀ e ∈ edges, e.exit = none → e.dst.pos = pt.pos → e.dst.phase = 1 → Supplies (takenName pt.pos) e

private theorem empty : Sends (σ := σ) pt [] := fun _ h => by cases h

private theorem away {edges : List (SymEdge σ)} (off : Formed.To (RootTypes.Off pt) edges) : Sends pt edges :=
  fun e he live pos one => (off e he live ⟨pos, one⟩).elim

set_option maxHeartbeats 1000000 in
private theorem set_sends (rd : ActReads σ) (fuel : Nat) {s : Tree}
    (stands : stmtAt fn.body pt.pos = some s0) (zero : pt.phase = 0)
    (kind : s.prod = "set_stmt") (original : s0.stmt.prod = "set_stmt") (update : updatedBy? prm src fn.name s = none) :
    Sends pt (stmtEdges prm sp src fn pt s rd fuel) := by
  have still : prodAt fn.body pt.pos ≠ some "loop_stmt" := by simp [prodAt, stands, original]
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have forward : RootTypes.AimsOff pt next :=
    RootTypes.off_between still fun a h => RootTypes.resume_between _ _ _ _ _ a h
  have ordinary : ∀ acts, Sends pt (edge 0 next acts none []) :=
    fun _ => away (RootTypes.off_mk forward)
  have continued : ∀ dc after, Sends pt (callEdge 0 next dc after) := by
    intro dc after
    simp only [callEdge, callEdgeWith]
    split
    · exact away (RootTypes.off_mk forward)
    · exact empty
  have entered : ∀ dc, Sends pt (callEdge 0 again dc []) := by
    intro dc
    simp only [callEdge, callEdgeWith]
    split
    · next made =>
      intro e he _ _ _
      simp only [mkEdge, again, Option.map_some, stays_here stands, Option.toList_some,
        List.map_cons, List.map_nil, List.mem_singleton] at he
      subst e
      exact ⟨rfl, .inl ⟨_, rfl, (RootTypes.info_result made).1⟩⟩
    · exact empty
  have handle : ∀ t, Sends pt (objectEdge again t (nm0 "result") (hiddenName "result" pt.pos) []) := by
    intro t
    simp only [objectEdge]
    split
    · split
      · next acts v ty made type =>
        intro e he _ _ _
        obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
        obtain ⟨_, _, passed, none_, made'⟩ := RootTypes.mk_at stands mem
        refine ⟨passed, .inr ⟨fun _ => trivial, none_, ty, ?_⟩⟩
        change Act.own (takenName pt.pos) ty ∈ e0.acts
        rw [made']
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      · exact empty
    · exact empty
  simp only [zero, Formed.early0, test, Option.getD_none, kind, ↓reduceIte]
  split
  · next p e target expr =>
    rw [update]
    cases declaredCall? prm sp src fn.name e with
    | some dc =>
      dsimp only
      split
      · exact entered _
      · split
        · exact continued _ _
        · exact empty
    | none =>
      dsimp only
      split
      · exact handle _
      · split
        · split
          · exact ordinary _
          · exact empty
        · exact empty
  · exact empty

/-- Appending a part move's leaves preserves the call's result name or
the act that made the handle. -/
private theorem with_leaves {e : SymEdge σ} {x : String} (h : Supplies x e) (leaves alone : List (Act σ))
    (p : SourcePt) :
    Supplies x (match e.call with
      | some c => { e with src := p, call := some { c with after := c.after ++ leaves } }
      | none => { e with src := p, acts := e.acts ++ alone }) := by
  rcases h with ⟨passed, ⟨c, called, name⟩ | ⟨all, none_, ty, mem⟩⟩
  · rw [called]
    exact ⟨passed, .inl ⟨_, rfl, name⟩⟩
  · rw [none_]
    exact ⟨passed, .inr ⟨all, rfl, ty, List.mem_append_left _ mem⟩⟩

theorem set_back {e : SymEdge σ} (he : e ∈ symEdgesOf prm sp src fn pt) (live : e.exit = none)
    (one : e.dst.phase = 1) (hs : stmtAt fn.body e.dst.pos = some s0)
    (kind : s0.stmt.prod = "set_stmt") (update : updatedBy? prm src fn.name (RootTypes.rowStmt fn e.dst.pos s0) = none) :
    e.dst.pos = pt.pos ∧ pt.phase = evalPhase fn pt.pos ∧ Supplies (takenName pt.pos) e := by
  rcases (RootTypes.symEdges_land prm sp src e he live).result one with bad | bad | ⟨same, first⟩
  · simp [prodAt, hs, kind] at bad
  · simp [prodAt, hs, kind] at bad
  refine ⟨same, first, ?_⟩
  rw [same] at hs update
  have stmt := (RootTypes.rowStmt_prod fn pt.pos s0).trans kind
  have stage : listStage? prm src fn.name s0.stmt pt.phase = none := by simp [listStage_eq, kind]
  unfold evalPhase at first
  rw [hs, Option.bind_some] at first
  unfold symEdgesOf at he
  rw [hs] at he
  dsimp only at he
  rw [stage] at he
  dsimp only at he
  have plain : statementMove? prm src fn.name (scopeAt fn pt.pos) s0.stmt =
      partMove? (scopeAt fn pt.pos) s0.stmt := by simp [statementMove?, stagedList?, kind]
  rw [plain] at he
  cases moves : partMove? (scopeAt fn pt.pos) s0.stmt with
  | none =>
    rw [moves] at he first
    rw [RootTypes.rowStmt_none moves] at stmt update
    exact set_sends _ _ hs first stmt kind update e he live same one
  | some m =>
    rw [moves] at he first
    have first : pt.phase = afterPartMove := first
    rw [RootTypes.rowStmt_some moves] at stmt update
    dsimp only at he
    rw [ite_eq_right (by rw [first]; decide), ite_eq_left (by rw [first]; rfl)] at he
    obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
    have before : e0.exit = none ∧ e0.dst.pos = pt.pos ∧ e0.dst.phase = 1 := by
      cases called : e0.call <;> rw [called] at live same one <;> exact ⟨live, same, one⟩
    exact with_leaves (set_sends (pt := { pt with phase := 0 }) _ _ hs rfl stmt kind update
      e0 mem before.1 before.2.1 before.2.2) ((m.names pt.pos).map fun (_, r) => .leave r)
      ((if e0.dst.phase == 16 then [] else m.names pt.pos).map fun (_, r) => .leave r) pt

end SlotOrigin

/-- An assignment reading the result slot can use the type of the
symbolic value under every valuation of its run. -/
theorem Here.set_value {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop}
    (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (one : f.point.phase = 1)
    (kind : s0.stmt.prod = "set_stmt")
    (update : updatedBy? (R.params src) (R.source src) fn.name (RootTypes.rowStmt fn f.point.pos s0) = none) :
    SlotValue st0 inputs (takenName f.point.pos) := by
  refine h.result_value (B := fun _ => True) accepts reads laws one (fun _ => trivial) ?_
  intro e he dst
  obtain ⟨mem, none_⟩ := live_edge he
  have stands := h.stands
  rw [← dst] at stands one update ⊢
  obtain ⟨pos, first, gives⟩ := SlotOrigin.set_back (edge_at _ _ _ fn mem).1 none_ one stands kind update
  rw [pos]
  exact ⟨rfl, first, gives⟩

end Kernel.FormsProof
