import Whitefoot.DescribeProof.LedCalls
import Whitefoot.DescribeProof.KnownReferents.Functions

/-!
# The sources of offsets on symbolic edges (#2191)

A call has two transfers. A start has its own argument evaluation.
Keep their sources separate, including when temporary names leave at
the end of a return-list member.
-/

namespace Kernel.LedAlike

open DescribeProof
open DescribeProof.RootTypes (scopeReads heldReads)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pt : SourcePt}
  {q : Option Arrival} {k : Nat} {est : List String} {owns : List (String × String)}
  {acts after : List (Act σ)} {info : CallInfo σ} {applies : Option String}

structure EdgeSources (f : SourceFn) (e : SymEdge σ) : Prop where
  acts : PathSources f e.acts
  after : ∀ c, e.call = some c → PathSources f c.after
  start : ∀ x, e.start = some x → PathSources f x.1

def EdgesSources (f : SourceFn) (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, EdgeSources f e

theorem EdgesSources.nil : EdgesSources (σ := σ) f [] := fun _ h => by cases h

theorem leaves_sources {α : Type} (xs : List α) (name : α → String) :
    PathSources f (xs.map fun x => Act.leave (σ := σ) (name x)) := by
  apply PathSources.all_short
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  intro _ _ h
  cases h

theorem edge_sources (w : PathSources f acts) :
    EdgesSources f (mkEdge f pt est k q acts none owns) := by
  intro e he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  exact ⟨w.append (leaves_sources _ id), (fun _ h => nomatch h), fun _ h => nomatch h⟩

theorem call_edge_sources (w : PathSources f acts) (u : PathSources f after) :
    EdgesSources f (mkEdge f pt est k q acts (some { info, after, applies }) owns) := by
  intro e he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  refine ⟨w, fun c eq => ?_, fun _ h => nomatch h⟩
  cases eq
  exact u.append (leaves_sources _ id)

theorem object_sources {xs : List (SymEdge σ)} (o : Option (List (Act σ) × String)) (h : EdgesSources f xs) :
    EdgesSources f (xs.map ({ · with object := o })) := by
  intro e he
  obtain ⟨e, member, rfl⟩ := List.mem_map.1 he
  have w := h e member
  exact ⟨w.acts, w.after, w.start⟩

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem scope_sources {s : Tree} (hs : stmtAt f.body pt.pos = some s) :
    EvaluationSources f (scopeReads prm sp src f pt.pos) := by
  apply evaluation_row reads hf (pt := pt) (tree := s.stmt) (n := s.stmt.tokens.length * 4 + 8)
    (pos := pt.pos) (w := id)
  rw [rowReads, hs]
  exact List.mem_cons_self

theorem held_sources {s : Tree} (hs : stmtAt f.body pt.pos = some s) {m : PartMove}
    (slot : m ∈ heldMoves prm src f pt.pos pt.phase) :
    EvaluationSources f (heldReads m pt.pos (scopeReads prm sp src f pt.pos)) := by
  apply evaluation_row reads hf (pt := pt) (tree := m.stmt) (n := s.stmt.tokens.length * 4 + 8)
    (pos := pt.pos) (w := m.written)
  rw [rowReads, hs]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨m, slot, rfl⟩))

theorem list_sources {s : Tree} {es : List Tree} {i : Nat} {second : Bool}
    (hs : stmtAt f.body pt.pos = some s)
    (stage : listStage? prm src f.name s.stmt pt.phase = some (es, i, second)) (fuel : Nat) :
    EdgesSources f (listEdges prm sp src f pt (scopeReads prm sp src f pt.pos) fuel es i second) := by
  have held := RootTypes.stage_held hs stage
  have plain := scope_sources reads hf (pt := pt) hs
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ {rd e leaves}, EvaluationSources f rd → PathSources f leaves →
      EdgesSources f (value rd e leaves) := by
    intro rd e leaves source done
    have quiet : ∀ {acts owns}, PathSources f acts → EdgesSources f
        (mkEdge f pt [] 0 (some ((pt.pos, afterListed es.length i), [])) (acts ++ leaves) none owns) :=
      fun w => edge_sources (w.append done)
    simp only [value]
    split
    · split
      · next made => exact call_edge_sources (call_sources source made) done
      · exact .nil
    · split
      · next made _ =>
        have paths := (evaluated source fuel).atom _ _ _ made
        exact object_sources _ (quiet (paths.append (.short (fun _ _ h => by cases h))))
      · exact .nil
    · exact .nil
    · split
      · next made => exact quiet (expr_sources source made)
      · exact .nil
  clear_value value
  split
  · exact .nil
  · next e he =>
    rw [he, Option.bind_some] at held
    split
    · exact hValue plain .nil
    · next m moves =>
      have moves : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = some m := moves
      rw [moves] at held
      have slot : m ∈ heldMoves prm src f pt.pos pt.phase := by rw [held]; exact List.mem_cons_self
      dsimp only
      split
      · exact hValue (held_sources reads hf (pt := pt) hs slot) (leaves_sources (m.names pt.pos) Prod.snd)
      · split
        · next made => exact edge_sources (move_sources plain made)
        · exact .nil

open DescribeProof.KnownReferents

def StatementSources (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : Prop :=
  ∀ (pt : SourcePt) {s0 s m rd}, pt.fn = f.name → stmtAt f.body pt.pos = some s0 →
    RowSource prm sp src f pt.pos m rd s0 s → EvaluationSources f rd → ∀ fuel,
      EdgesSources f (stmtEdges prm sp src f pt s rd fuel)

variable (rows : StatementSources prm sp src f)
include rows

theorem sym_sources (fn : pt.fn = f.name) :
    EdgesSources f (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact EdgesSources.nil
  · next s0 hs =>
    dsimp only
    split
    · next es i second stage => exact list_sources reads hf hs stage _
    · next staged =>
      have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
        Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
      split
      · exact rows pt fn hs (row_plain reads hf hs) (scope_sources reads hf (pt := pt) hs) _
      · next m moves =>
        have mem : m ∈ heldMoves prm src f pt.pos pt.phase := by
          rw [RootTypes.unstaged_held hs stage, moves]
          exact List.mem_cons_self
        have source := row_second reads hf hs moves mem
        have inputs := held_sources reads hf (pt := pt) hs mem
        split
        · split
          · next made =>
            intro e he
            cases List.mem_singleton.1 he
            exact ⟨move_sources (scope_sources reads hf (pt := pt) hs) made, (fun _ h => nomatch h), fun _ h => nomatch h⟩
          · exact EdgesSources.nil
        · split
          · intro e he
            obtain ⟨edge, member, rfl⟩ := List.mem_map.1 he
            have w := rows { pt with phase := 0 } fn hs source inputs _ edge member
            have done := leaves_sources (σ := σ) (f := f) (m.names pt.pos) Prod.snd
            cases called : edge.call with
            | none => exact ⟨w.acts.append done, (fun _ h => nomatch h), w.start⟩
            | some c =>
              refine ⟨w.acts, fun call h => ?_, w.start⟩
              cases h
              exact (w.after c called).append done
          · exact rows pt fn hs source inputs _

end Kernel.LedAlike
