import Whitefoot.DescribeProof.CallLanding
import Whitefoot.DescribeProof.Formed.Targets

/-!
# A call in one expression of a return list (part L8, #2187)

At stage i the return writes just slot i. Both readings advance to the
next expression, or to the row that takes all slots. A preceding part
move adds only the leaves of its temporary bindings.
-/

namespace Kernel.DescribeProof.CallLanding

open CallEdges EntryCalls _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {f : SourceFn} {pt entry resume : SourcePt} {act : ActId} {given : List (String × Held)}
  {dests : List Place} {r : StrandReach} {u v : Store} {es : List RowEvent}
  {ed : SymEdge σ} {c : SymCall σ} {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}

structure ListLanding (f : SourceFn) (pt : SourcePt) (xs : List Tree) (i : Nat)
    (ed : SymEdge σ) (c : SymCall σ) : Prop where
  result : c.info.result = s!"{pt.pos}.{pt.phase} result"
  arguments : ArgumentActs ed.acts
  continues : ed.exit = none
  destination : ed.dst = { pt with phase := afterListed xs.length i }
  passed : ed.passed = []
  leaves : ∃ held, (held = [] ∨ ∃ e m, xs[i]? = some e ∧
      partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = some m ∧ held = m.names pt.pos) ∧
    c.after = held.map (fun x => Act.leave x.2) ++
      (leavingRootsBy posInfo f pt.pos pt.phase ed.dst.pos ed.dst.phase []).map Act.leave

private theorem list_edge_lands {rd : ActReads σ} {fuel : Nat} {e : Tree} {dc : DeclaredCall σ}
    (caller : pt.caller = none) (stands : stmtAt f.body pt.pos = some t)
    (scope : rd.names = scopeAt f pt.pos) (listed : listedExpr rd.names xs i second = some e)
    (decl : declaredCall? prm sp src f.name e = some dc)
    (edge : ed ∈ listEdges prm sp src f pt rd fuel xs i second) (called : ed.call = some c) :
    ListLanding f pt xs i ed c := by
  revert edge
  unfold listEdges
  extract_lets nm value
  intro edge
  have finish : ∀ (reads : ActReads σ) (held : List (String × String)),
      (held = [] ∨ ∃ x m, xs[i]? = some x ∧ partMove? (scopeAt f pt.pos) (.node "return_stmt" [x]) = some m ∧
        held = m.names pt.pos) →
      ed ∈ value reads e (held.map fun x => Act.leave x.2) → ListLanding f pt xs i ed c := by
    intro reads held parts mem
    simp only [value, decl] at mem
    split at mem
    · rename_i given
      unfold mkEdge at mem
      obtain ⟨⟨⟨pos, phase⟩, passed⟩, there, rfl⟩ := List.mem_map.1 mem
      cases called
      have eq := Option.mem_toList.1 there
      rw [Option.map_some, stays_here stands] at eq
      cases eq
      have resultName : nm "result" = s!"{pt.pos}.{pt.phase} result" := by
        change (toString pt.pos ++ "." ++ toString pt.phase ++ " ") ++ "result" =
          toString pt.pos ++ "." ++ toString pt.phase ++ " result"
        rw [String.append_assoc, show " " ++ "result" = " result" by decide]
      refine ⟨(info_result given).trans resultName, RootTypes.info_each (P := fun a => argumentAct a = true)
        (walks_arguments reads fuel).atom given, rfl, ?_, rfl, held, parts, rfl⟩
      simp only [caller]
    · cases mem
  obtain ⟨x, there, listed⟩ := Option.bind_eq_some_iff.mp listed
  rw [there] at edge
  cases whole : partMove? rd.names (.node "return_stmt" [x]) with
  | none =>
    simp only [whole, Option.some.injEq] at listed
    subst e
    simp only [whole] at edge
    exact finish rd [] (.inl rfl) edge
  | some m =>
    cases second with
    | false => simp [whole] at listed
    | true =>
      simp only [whole, ↓reduceIte, Option.some.injEq] at listed
      subst e
      simp only [whole, ↓reduceIte] at edge
      exact finish { rd with names := m.names pt.pos ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) }
        (m.names pt.pos) (.inr ⟨x, m, there, by rw [← scope]; exact whole, rfl⟩) edge

theorem stage_lands (found : src.fn? pt.fn = some f) (named : pt.fn = f.name) (caller : pt.caller = none)
    (stands : stmtAt f.body pt.pos = some t)
    (ran : execRow r (sourceRowOf prm src posInfo pt act) u [] = .ok v es (.call entry given dests resume))
    (edge : ed ∈ symEdgesOf prm sp src f pt) (called : ed.call = some c)
    (stage : listStage? prm src f.name t.stmt pt.phase = some (xs, i, second)) :
    EntryOf prm src f.name entry c.info.callee ∧ dests = [listSlot act i] ∧
      resume = { pt with phase := afterListed xs.length i } ∧ ListLanding f pt xs i ed c := by
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f pt.pos = some pi ∧ pi.stmt = t.stmt ∧
      pi.scope = scopeAt f pt.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have stage' : listStage? prm src pt.fn pi.stmt pt.phase = some (xs, i, second) := by
    rw [named, st]
    exact stage
  unfold sourceRowOf sourceRowWith at ran
  simp only [caller, found, info, stage'] at ran
  obtain ⟨e, listed, enters, places, next⟩ := own_execRow_finishes r listRow_called ran
  rw [sc] at listed
  rw [named] at enters
  obtain ⟨name, names, entryAt⟩ := enters.names
  obtain ⟨e', dc, other, decl, byDecl⟩ := (symEdges_stage stands stage edge).2.1 c called
  obtain rfl := Option.some.inj (listed.symm.trans other)
  refine ⟨?_, places, next, ?_⟩
  · rw [byDecl.callee, (names_declared names decl).2]
    exact entryAt
  unfold symEdgesOf at edge
  simp only [stands, stage] at edge
  exact list_edge_lands caller stands rfl listed decl edge called

end Kernel.DescribeProof.CallLanding
