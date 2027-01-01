module

public import Whitefoot.ArgumentOffsets

/-! # The source occurrence of a call in the final function view -/

@[expose] public section

namespace Kernel.ReadProgram

private theorem set_origin {xs : List (NodeView Ty)} {j k : Nat} {x n : NodeView Ty}
    (hit : (xs.set k x)[j]? = some n) : xs[j]? = some n ∨ (j = k ∧ n = x) := by
  obtain ⟨lt, atJ⟩ := List.getElem?_eq_some_iff.mp hit
  by_cases eq : j = k
  · subst k
    simp at atJ
    exact .inr ⟨rfl, atJ.symm⟩
  · exact .inl (List.getElem?_eq_some_iff.mpr ⟨by simpa using lt, by
      simpa [List.getElem_set, eq, Ne.symm eq] using atJ⟩)

/-- Only subnodes with call, update or start events consume a call. -/
def StatementReader.consumes (s : StatementReader) (p : Nat × Nat) : Bool :=
  ((s.prior p.2).join).isSome

def StatementReader.inserted (s : StatementReader) (p : Nat × Nat) (c : Modules.CallW)
    (node : NodeView Ty) : Prop :=
  ∃ prior use, s.prior p.2 = some (some prior) ∧ s.useAt p.2 prior = some use ∧
    s.reader.r.callNode s.reader.ps s.reader.o s.reader.prog s.reader.input s.reader.points.flow
      (s.point p.1) s.i s.stmt s.tree c use = some node

theorem StatementReader.visit_origin {s : StatementReader} {cur next : CallCursor}
    {p : Nat × Nat} (run : s.visit cur p = some next) :
    next.remaining = cur.remaining.drop (if s.consumes p then 1 else 0) ∧
    ∀ (j : Nat) node, next.out.nodes[j]? = some node →
      cur.out.nodes[j]? = some node ∨
      (j = p.2 ∧ ∃ c, cur.remaining[0]? = some c ∧ s.inserted p c node) := by
  obtain ⟨ph, k⟩ := p
  unfold visit at run
  obtain ⟨prior, hp, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨use, hu, run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨effects, _, run⟩ := Option.bind_eq_some_iff.mp run
  cases prior with
  | none =>
    cases run
    exact ⟨by simp [consumes, hp], fun _ _ h => .inl h⟩
  | some prior =>
    dsimp only at run
    split at run
    · rename_i c rest rem
      obtain ⟨kind, made, run⟩ := Option.bind_eq_some_iff.mp run
      cases run
      refine ⟨by simp [consumes, hp, rem], ?_⟩
      intro j node hit
      rcases set_origin (xs := cur.out.nodes) (k := k) (x := kind) hit with old | ⟨eq, rfl⟩
      · exact .inl old
      · exact .inr ⟨eq, c, by rw [rem]; rfl, prior, use, hp, hu, made⟩
    · cases run

/-- The call comes from the ordinal counted on this very prefix. In
particular, earlier plain return expressions contribute no call. -/
theorem StatementReader.visits_origin {s : StatementReader} {cur out : CallCursor}
    {js : List (Nat × Nat)} {j : Nat} {node : NodeView Ty}
    (run : js.foldlM s.visit cur = some out) (hit : out.out.nodes[j]? = some node) :
    cur.out.nodes[j]? = some node ∨
    ∃ before ph after c, js = before ++ (ph, j) :: after ∧
      cur.remaining[(before.filter s.consumes).length]? = some c ∧ s.inserted (ph, j) c node := by
  induction js generalizing cur with
  | nil => cases run; exact .inl hit
  | cons p js ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next, step, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨remaining, origin⟩ := visit_origin step
    rcases ih rest with earlier | ⟨before, ph, after, c, eq, atCall, made⟩
    · rcases origin j node earlier with old | ⟨rfl, c, atCall, made⟩
      · exact .inl old
      · exact .inr ⟨[], p.1, js, c, rfl, atCall, made⟩
    · refine .inr ⟨p :: before, ph, after, c, by rw [eq]; rfl, ?_, made⟩
      rw [remaining, List.getElem?_drop] at atCall
      cases used : s.consumes p <;> simpa [used, Nat.add_comm] using atCall

/-- The control graph numbers additional vertices for empty chains and
invariants. Its executable nodes are exactly those supplied by the reader. -/
theorem Points.control_nodes {ps : Points} {r : RecordBody} {nodes : List (NodeView Ty)}
    {effects : Nat → List PathAccess} {view : BodyView Ty} {written : List (Nat × Modules.Site)}
    (made : ps.control r nodes effects = some (view, written)) : view.nodes = nodes := by
  unfold control at made
  repeat' obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
  cases made
  rfl

end Kernel.ReadProgram
