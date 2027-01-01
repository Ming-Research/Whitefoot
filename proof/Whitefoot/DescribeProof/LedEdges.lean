module

public import Whitefoot.DescribeProof.LedCalls
public import Whitefoot.DescribeProof.KnownReferents.Functions

/-!
# The sources of offsets on symbolic edges (#2191)

A call has two transfers. A start has its own argument evaluation.
Keep their sources separate, including when temporary names leave at
the end of a return-list member.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof
open DescribeProof.RootTypes (scopeReads savedReads)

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
    EvaluationSources f (savedReads m pt.pos (saveIndex prm src f pt.pos pt.phase)
      (scopeReads prm sp src f pt.pos)) := by
  apply evaluation_row reads hf (pt := { fn := pt.fn, pos := pt.pos, phase := pt.phase })
    (tree := m.stmt) (n := s.stmt.tokens.length * 4 + 8)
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
    dsimp only [listedItem, ListedItem.evaluated]
    split
    · exact hValue plain .nil
    · next m moves =>
      have moves : partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = some m := moves
      rw [moves] at held
      have slot : m ∈ heldMoves prm src f pt.pos pt.phase := by rw [held]; exact List.mem_cons_self
      have inputs := held_sources reads hf (pt := pt) hs slot
      rw [RootTypes.save_index hs stage] at inputs
      split
      · exact hValue inputs (leaves_sources (m.savedNames pt.pos (some i)) Prod.snd)
      · split
        · next made => exact edge_sources (move_sources plain made)
        · exact .nil

end Kernel.LedAlike
