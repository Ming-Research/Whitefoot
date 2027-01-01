module

public import Whitefoot.DescribeProof.RootTypes.Edged
public import Whitefoot.DescribeProof.SiteEdges

/-!
# Only an atomic statement's start opens a state (part L8)

An activation's record places the state of an object where the edge into an
atomic statement's block opened it (`openedAfter`). No edge from the first point
of another statement has such an act (`stmtEdges_atomless`), so a step of the
machine that leaves an activation at the first point of a statement that is not
atomic leaves its opened states as they were (`opens_atomless`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteEdges

open _root_.Kernel.DescribeProof.Formed
open RootTypes (ArmStep arm_steps mem_index parts_rootless update_rootless guarded)

variable {σ : StateSetting}

/-! ## Lists of acts that open no state -/

theorem closed_cons {a : Act σ} {xs : List (Act σ)} (h : opening a = false) (h' : Closed xs) : Closed (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem closed_one {a : Act σ} (h : opening a = false) : Closed [a] := closed_cons h closed_nil

theorem closed_map {α : Type} {l : List α} {F : α → Act σ} (h : ∀ x, opening (F x) = false) : Closed (l.map F) := by
  intro a mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact h x

theorem closed_flatten {ls : List (List (Act σ))} (h : ∀ l ∈ ls, Closed l) : Closed ls.flatten := by
  intro a mem
  obtain ⟨l, hl, mem⟩ := List.mem_flatten.1 mem
  exact h l hl a mem

theorem closed_take {n : Nat} {xs : List (Act σ)} (h : Closed xs) : Closed (xs.take n) :=
  fun a mem => h a (List.mem_of_mem_take mem)

theorem closed_rest {n : Nat} {p : Act σ → Bool} {xs : List (Act σ)} (h : Closed xs) : Closed ((xs.drop n).filter p) :=
  fun a mem => h a (List.mem_of_mem_drop (List.mem_filter.1 mem).1)

/-- No edge of a list opens a state. -/
def EdgesClosed (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, Closed e.acts

theorem edges_nil : EdgesClosed ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem edges_append {xs ys : List (SymEdge σ)} (h : EdgesClosed xs) (h' : EdgesClosed ys) : EdgesClosed (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem edges_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (h : ∀ x ∈ l, EdgesClosed (F x)) :
    EdgesClosed (l.flatMap F) := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  exact h x hx e he

theorem edges_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ} (keeps : ∀ e, (g e).acts = e.acts)
    (h : EdgesClosed es) : EdgesClosed (es.map g) := by
  intro e he
  obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
  rw [keeps e0]
  exact h e0 mem

/-! ## The arms of a match -/

theorem payload_closed {m : Matched σ} {name variant field : String} {a : Act σ}
    (h : m.payload name variant field = some a) : opening a = false := by
  unfold Matched.payload at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  · split at h
    · cases h
      rfl
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
      rfl

/-- What a match holds while an arm reads its payloads opens no state. -/
def HeldClosed (m : Option (Matched σ)) : Prop := ∀ m', m = some m' → Closed m'.hold ∧ Closed m'.drop

theorem matched_closed {rd : ActReads σ} {refOf : σ.Ty → Option σ.Ty} {fuel : Nat} {tmp v : String} {e : Tree} :
    HeldClosed (matchedOf rd refOf fuel tmp v e) := by
  intro m' h
  have value : ∀ m', some (Matched.value (σ := σ) tmp v) = some m' → Closed m'.hold ∧ Closed m'.drop := by
    intro m' h
    cases h
    exact ⟨closed_one rfl, closed_one rfl⟩
  unfold matchedOf at h
  dsimp only at h
  split at h
  · obtain ⟨⟨_, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact ⟨closed_nil, closed_nil⟩)
  · split at h
    · obtain ⟨⟨_, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact ⟨closed_nil, closed_nil⟩)
    · exact value _ h
  · exact value _ h

/-- The reads precede consumption, and the declarations follow it. -/
theorem closed_pairs {pairs : List (Act σ × Act σ)} {before middle : List (Act σ)}
    (first : Closed before) (between : Closed middle)
    (each : ∀ p ∈ pairs, opening p.1 = false ∧ opening p.2 = false) :
    Closed (before ++ pairs.map (·.1) ++ middle ++ pairs.map (·.2)) := by
  refine closed_append (closed_append (closed_append first ?_) between) ?_
  · intro a mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
    exact (each p hp).1
  · intro a mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
    exact (each p hp).2

theorem arm_closed {s : Tree} {pos : SPos} {v : String} {m : Option (Matched σ)} {after steps : List (Act σ)}
    (held : HeldClosed m) (tail : Closed after) (h : ArmStep s pos v m after steps) : Closed steps := by
  obtain ⟨a, k, pats, n, _, rfl | ⟨m', t, rest, takes, some_, _, rfl, each⟩⟩ := h
  · exact closed_cons rfl tail
  · obtain ⟨hold, drop⟩ := held m' some_
    refine closed_cons rfl (closed_append (closed_pairs (pairs := takes) hold tail fun l hl => ?_) drop)
    obtain ⟨b, _, name, take, ver, made, rfl⟩ := each l hl
    exact ⟨payload_closed made, rfl⟩

/-! ## The edges of a statement -/

section Statement

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}

theorem moves_closed {rd : ActReads σ} {fuel : Nat} {pos : SPos} {m : PartMove} {nm : String → String}
    {acts : List (Act σ)} (h : partMoveActs rd fuel pos m nm = some acts) : Closed acts := by
  unfold partMoveActs at h
  obtain ⟨holds, made, h⟩ := Option.bind_eq_some_iff.1 h
  have each : ∀ l ∈ holds, Closed l :=
    gives_mapM (P := fun l : List (Act σ) => Closed l) _ (fun ⟨x, a⟩ _ l h => by
      dsimp only at h
      obtain ⟨_, h⟩ := guarded h
      obtain ⟨⟨as, v⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact closed_append (closed_rootless (atom_rootless made)) (closed_one rfl)) holds made
  have h : some (holds.flatten ++ m.ended.map fun r => Act.write r [] .consumed (nm s!"{r} ended")) = some acts := h
  cases h
  exact closed_append (closed_flatten each) (closed_map fun _ => rfl)

theorem listEdges_closed (rd : ActReads σ) (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    EdgesClosed (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Closed leaves → EdgesClosed (value rd e leaves) := by
    intro rd e leaves h
    simp only [value]
    split
    · split
      · exact mkEdge_closed (closed_rootless (call_rootless (by assumption)))
      · exact edges_nil
    · split
      · next made _ =>
        exact edges_map (fun _ => rfl) (mkEdge_closed
          (closed_append (closed_append (closed_rootless (atom_rootless made)) (closed_one rfl)) h))
      · exact edges_nil
    · exact edges_nil
    · split
      · next made => exact mkEdge_closed (closed_append (closed_rootless (expr_rootless made)) h)
      · exact edges_nil
  split
  · exact edges_nil
  · dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _ closed_nil
    · split
      · exact hValue _ _ _ (closed_map fun _ => rfl)
      · split
        · next made => exact mkEdge_closed (moves_closed made)
        · exact edges_nil

set_option maxHeartbeats 4000000 in
/-- No edge from the first point of a statement that is not atomic opens a
state. -/
theorem stmtEdges_atomless {s : Tree} (rd : ActReads σ) (fuel : Nat) (zero : pt.phase = 0)
    (kind : s.prod ≠ "atomic_stmt") : EdgesClosed (stmtEdges prm sp src f pt s rd fuel) := by
  have other : (testKind? s).getD s.prod ≠ "atomic_stmt" := by
    cases test : testKind? s with
    | none => exact kind
    | some t =>
      rcases testKind_cases test with rfl | rfl
      · show "if_stmt" ≠ "atomic_stmt"
        decide
      · show "match_stmt" ≠ "atomic_stmt"
        decide
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts call owns, Closed acts → EdgesClosed (edge k q acts call owns) :=
    fun _ _ _ _ _ h => mkEdge_closed h
  have hWith : ∀ est (k : Nat) q dc after, EdgesClosed (callEdgeWith est k q dc after) := by
    intro est k q dc after
    simp only [callEdgeWith]
    split
    · next made => exact mkEdge_closed (closed_rootless (call_rootless made))
    · exact edges_nil
  have hCall : ∀ (k : Nat) q dc after, EdgesClosed (callEdge k q dc after) := hWith []
  have hBranches : ∀ acts c, Closed acts → EdgesClosed (branches acts c) := fun _ _ h =>
    edges_append (hEdge _ _ _ _ _ (closed_append h (closed_one rfl))) (hEdge _ _ _ _ _ (closed_append h (closed_one rfl)))
  have hSteps : ∀ after v m steps est, (steps, est) ∈ armSteps after v m → ArmStep s pt.pos v m after steps :=
    fun after v m steps est mem =>
    (arm_steps (x := (steps, est)) (pattern := armPattern) (A := fun k => nm s!"arm {k}")
      (N := fun k tag => nm s!"arm {k} {tag}") mem).1
  have hArms : ∀ acts after v m, Closed acts → Closed after → HeldClosed m →
      EdgesClosed (armEdges acts after v m) := by
    intro acts after v m h h' held
    simp only [armEdges]
    refine edges_flat fun ⟨⟨steps, est⟩, k⟩ hx => ?_
    exact mkEdge_closed (closed_append h (arm_closed held h' (hSteps _ _ _ _ _ (mem_index hx))))
  have hEnding : ∀ (k : Nat) acts call, Closed acts → EdgesClosed (ending k acts call) := by
    intro k acts call h e he
    simp only [ending, List.mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    exact h
  have hReturned : ∀ x ∈ returned, Closed x.2 := by
    intro x hx
    simp only [returned, List.mem_map] at hx
    obtain ⟨p, _, rfl⟩ := hx
    dsimp only
    split
    · exact closed_map fun _ => rfl
    · exact closed_nil
  have hReturning : ∀ (k : Nat) acts, Closed acts → EdgesClosed (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _ h
    · exact edges_flat fun x hx => hEdge _ _ _ _ _ (closed_append h (hReturned x hx))
  have hReturningCall : ∀ (k : Nat) dc after, EdgesClosed (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · next made => exact hEnding _ _ _ (closed_rootless (call_rootless made))
      · exact edges_nil
    · exact edges_flat fun x hx => hCall _ _ _ _
  have hObject : ∀ q e name holder after, Closed after → EdgesClosed (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · next made _ =>
        exact edges_map (fun _ => rfl) (hEdge _ _ _ _ _
          (closed_append (closed_append (closed_rootless (atom_rootless made)) (closed_one rfl)) h))
      · exact edges_nil
    · exact edges_nil
  have hStart : ∀ q e, EdgesClosed (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · next made => exact edges_map (fun _ => rfl) (hEdge _ _ _ _ _ (closed_rootless (start_rootless made)))
    · exact edges_nil
  have hSucceeded : ∀ v, Closed (succeeded v) := by
    intro v a mem
    simp only [succeeded] at mem
    obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hFailed : ∀ v, Closed (failed v) := by
    intro v
    simp only [failed]
    refine closed_cons rfl ?_
    generalize failure = found
    rcases found with _ | ⟨ty, k⟩
    · exact closed_nil
    · exact closed_cons rfl (closed_cons rfl (closed_cons rfl (closed_one rfl)))
  have hApart : ∀ es, apart = some es → EdgesClosed es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · next acts q made =>
        split
        · next value bs es read hbs hes =>
          refine hEdge _ _ _ _ _ ?_
          have whole := closed_rootless (rootless_one (reading_rootless _ _ _ read))
          have first := closed_append (closed_rootless (place_rootless made)) whole
          suffices Closed (acts ++ [value] ++ bs.map (·.1) ++ es ++ bs.map (·.2)) by
            simpa only [List.append_assoc, List.singleton_append] using this
          refine closed_pairs (pairs := bs) first ?_ ?_
          · repeat' split at hes
            all_goals first
              | (cases hes; done)
              | (cases hes
                 exact closed_nil)
              | (cases hes
                 exact closed_one rfl)
          · refine gives_mapM (P := fun p : Act σ × Act σ => opening p.1 = false ∧ opening p.2 = false)
              _ (fun ⟨fld, bd⟩ _ => ?_) bs hbs
            dsimp only
            split <;> first | exact gives_some ⟨rfl, rfl⟩ | exact gives_none
        · exact edges_nil
      · exact edges_nil
    · cases h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed
  have early : ¬ leavePhase 0 ≤ pt.phase := by
    rw [zero]
    decide
  rw [ite_eq_right early]
  clear early
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  all_goals first
    | exact absurd (at_.symm.trans zero) (by decide)
    | exact absurd dispatched other
    | skip
  all_goals
    with_reducible repeat' first
      | exact edges_nil
      | exact hStart _ _
      | exact hApart _ rfl
      | exact hCall _ _ _ _
      | exact hReturningCall _ _ _
      | (refine hEdge _ _ _ _ _ ?_)
      | (refine hBranches _ _ ?_)
      | (refine hReturning _ _ ?_)
      | (refine hObject _ _ _ _ _ ?_)
      | (refine edges_append ?_ ?_)
      | exact edges_flat fun _ _ => hWith _ _ _ _ _
      | (refine hArms _ _ _ _ ?_ ?_ matched_closed)
      | exact hSucceeded _
      | exact hFailed _
      | exact closed_nil
      | exact closed_rootless (expr_rootless (by assumption))
      | exact closed_rootless (target_rootless (by assumption))
      | exact closed_rootless (parts_rootless (N := fun i => nm s!"value {i}") (by assumption))
      | exact closed_rootless (parts_rootless (by assumption))
      | exact closed_rootless (atom_rootless (by assumption))
      | exact closed_rootless (update_rootless (by assumption)).1
      | exact closed_take (closed_rootless (expr_rootless (by assumption)))
      | exact closed_rest (closed_rootless (expr_rootless (by assumption)))
      | exact closed_map fun _ => by with_unfolding_all rfl
      | (refine closed_append ?_ ?_)
      | (refine closed_cons (by with_unfolding_all rfl) ?_)
      | split
      | (dsimp only)

end Statement

/-- The row at the first point of a statement that is not atomic, and that moves
no part of a binding, opens no state. -/
theorem opens_atomless {R : Reader} {src : SourceProgram} (reads : R.Reads src) {f : SourceFn} {pt : SourcePt}
    {s0 : Tree} (fn : (R.source src).fn? pt.fn = some f) (zero : pt.phase = 0) (at_ : stmtAt f.body pt.pos = some s0)
    (kind : s0.stmt.prod ≠ "atomic_stmt") (whole : partMove? (scopeAt f pt.pos) s0.stmt = none) :
    (R.symbolic src).opens pt = [] := by
  refine opens_none reads fn fun e he => ?_
  cases stage : listStage? (R.params src) (R.source src) f.name s0.stmt pt.phase with
  | some found =>
    obtain ⟨es, i, second⟩ := found
    simp only [symEdgesOf, at_, stage] at he
    exact listEdges_closed _ _ _ _ _ e he
  | none =>
    simp only [symEdgesOf, at_, stage, statementMove_none whole] at he
    exact stmtEdges_atomless _ _ zero kind e he

end SiteEdges
end DescribeProof
end Kernel
