module

public import Whitefoot.DescribeProof.Forms.ListArrival
public import Whitefoot.DescribeProof.RootTypes.Arrive
public import Whitefoot.DescribeProof.CallLanding
public import Whitefoot.DescribeProof.Formed.Targets

/-!
# A call in one expression of a return list (part L8, #2187)

At stage i the return writes just slot i. Both readings advance to the
next expression, or to the row that takes all slots. A preceding part
move adds only the leaves of its temporary bindings.
-/

@[expose] public section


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
      partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = some m ∧ held = m.savedNames pt.pos (some i)) ∧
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
        held = m.savedNames pt.pos (some i)) →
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
        (argument_walks reads fuel).atom given, rfl, ?_, rfl, held, parts, rfl⟩
      simp only [caller]
    · cases mem
  obtain ⟨x, there, listed⟩ := Option.bind_eq_some_iff.mp listed
  dsimp only [listedItem, ListedItem.evaluated] at listed
  rw [there] at edge
  dsimp only [listedItem, ListedItem.evaluated] at edge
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
      exact finish { rd with names := m.savedNames pt.pos (some i) ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) }
        (m.savedNames pt.pos (some i)) (.inr ⟨x, m, there, by rw [← scope]; exact whole, rfl⟩) edge

/-- The phase used by listedValues is the one that evaluates the call.
An odd phase has a preceding move, and the first element starts at zero. -/
private theorem listed_phase {x e : Tree}
    (live : ed ∈ liveEdges prm sp src f) (source : ed.src = pt)
    (stands : stmtAt f.body pt.pos = some t)
    (stage : listStage? prm src f.name t.stmt pt.phase = some (xs, i, second))
    (listed : listedExpr (scopeAt f pt.pos) xs i second = some e) (there : xs[i]? = some x) :
    (listedItem (scopeAt f pt.pos) i x).produces = pt.phase := by
  dsimp only [listedItem, ListedItem.produces, ListedItem.resume]
  have idx : i = if pt.phase = 0 then 0 else (pt.phase - 20) / 2 := (RootTypes.stage_next stage).1
  unfold listedExpr at listed
  rw [there, Option.bind_some] at listed
  dsimp only [listedItem] at listed
  cases move : partMove? (scopeAt f pt.pos) (.node "return_stmt" [x]) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases (RootTypes.stage_return stage).2.1 with zero | large
    · simp [zero] at idx
      simp [idx, zero]
    have high := FormsProof.ListStage.live_stage_source live (s0 := t)
      (by rw [source]; exact stands) (stage_facts stage).1 (by rw [source]; exact large)
    rw [source] at high
    obtain ⟨skip, held⟩ := high
    have even : (pt.phase - 20) % 2 ≠ 1 := by
      intro odd
      obtain ⟨a, found, moved⟩ := held odd
      rw [ite_eq_right (by omega : pt.phase ≠ 0)] at idx
      rw [← (stage_facts stage).2.1, ← idx, there] at found
      have eq := Option.some.inj found
      subst a
      simp [move] at moved
    split at idx <;> split <;> omega
  | some m =>
    cases second with
    | false => simp [move] at listed
    | true =>
      have large : 20 ≤ pt.phase := by
        rcases (RootTypes.stage_return stage).2.1 with zero | large
        · exact absurd ((RootTypes.stage_return stage).2.2 zero) (by decide : true ≠ false)
        exact large
      have odd : ((pt.phase - 20) % 2 == 1) = true :=
        congrArg (fun a => a.2.2) (Option.some.inj (((RootTypes.stage_next stage).2 _ large).symm.trans stage))
      have mod := eq_of_beq odd
      simp only [Option.isSome_some, ↓reduceIte]
      split at idx <;> omega

def ListName (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) (xs : List Tree) (i : Nat) (ed : SymEdge σ) (c : SymCall σ) : Prop :=
  ed ∈ liveEdges prm sp src f → ed.src = pt →
    (listedValues prm sp src f.name pt.pos (scopeAt f pt.pos) xs)[i]? = some c.info.result

/-- Both a body call and an operation derive the name from the original
item. The expression evaluated at this stage may use held operands. -/
theorem stage_call_lands (caller : pt.caller = none) (stands : stmtAt f.body pt.pos = some t)
    (edge : ed ∈ symEdgesOf prm sp src f pt) (called : ed.call = some c)
    (stage : listStage? prm src f.name t.stmt pt.phase = some (xs, i, second))
    (original : ∃ x, xs[i]? = some x ∧ (declaredCall? prm sp src f.name x).isSome = true) :
    ListLanding f pt xs i ed c ∧ ListName prm sp src f pt xs i ed c := by
  obtain ⟨e, dc, listed, decl, _⟩ := (symEdges_stage stands stage edge).2.1 c called
  unfold symEdgesOf at edge
  simp only [stands, stage] at edge
  have land := list_edge_lands caller stands rfl listed decl edge called
  refine ⟨land, fun live source => ?_⟩
  obtain ⟨_, rfl, _⟩ := stage_facts stage
  obtain ⟨x, there, declared⟩ := original
  have phase := listed_phase live source stands stage listed there
  have zipped : (t.stmt.kids.filter (·.prod == "expr")).zipIdx[i]? = some (x, i) := by
    simp [List.getElem?_zipIdx, there]
  rw [listedValues, List.getElem?_map, zipped, Option.map_some, land.result]
  dsimp only
  rw [phase, ite_eq_left declared]
  change some ((toString pt.pos ++ "." ++ toString pt.phase ++ " ") ++ "result") =
    some (toString pt.pos ++ "." ++ toString pt.phase ++ " result")
  rw [String.append_assoc, show " " ++ "result" = " result" by decide]

/-- The result places and successor recorded by each returning control. -/
inductive Resumes : Control SourcePt → List Place → SourcePt → Prop
  | body {entry args dests next} : Resumes (.call entry args dests next) dests next
  | host {fn args waits dest writes next} : Resumes (.host fn args waits dest writes next) [dest] next

/-- Recover the same external lookup that supplied the host control. -/
def ResultSource (prm : RowParams) (src : Source) (caller : String) (name : String) :
    Control SourcePt → Prop
  | .call entry .. => EntryOf prm src caller entry name
  | .host fn _ waits .. => ∃ offset t names, prm.target caller offset = some t ∧
      t.kind = .host fn names false ∧ t.name = name ∧ t.waits = waits
  | _ => False

def Operand (prm : RowParams) (src : Source) (caller : String) (e : Tree) : Control SourcePt → Prop
  | .call entry args .. => Enters prm src caller false e entry args
  | .host fn _ waits .. => HostRow prm src caller e fn waits false
  | _ => False

variable {ctl : Control SourcePt}

theorem Resumes.names (returns : Resumes ctl dests resume) {caller : String} {e : Tree}
    (operand : Operand prm src caller e ctl) :
    ∃ name, Names prm src caller false e name ∧ ResultSource prm src caller name ctl := by
  cases returns with
  | body => exact Enters.names operand
  | host =>
    obtain ⟨t, ts, writes, found, kind, wait⟩ := operand
    obtain ⟨ck, n, kids, mark, callee, inst⟩ := instance_shape found
    obtain ⟨tok, _, target⟩ := Option.bind_eq_some_iff.mp inst
    exact ⟨t.name, ⟨ck, kids, mark, .inr ⟨n, t, callee, inst, rfl⟩⟩,
      tok.start, t, writes, target, kind, rfl, wait rfl⟩

theorem stage_lands (returns : Resumes ctl dests resume) (found : src.fn? pt.fn = some f) (named : pt.fn = f.name) (caller : pt.caller = none)
    (stands : stmtAt f.body pt.pos = some t)
    (ran : execRow r (sourceRowOf prm src posInfo pt act) u [] = .ok v es ctl)
    (edge : ed ∈ symEdgesOf prm sp src f pt) (called : ed.call = some c)
    (stage : listStage? prm src f.name t.stmt pt.phase = some (xs, i, second)) :
    ResultSource prm src f.name c.info.callee ctl ∧ dests = [listSlot act i] ∧
      resume = { pt with phase := afterListed xs.length i } ∧ ListLanding f pt xs i ed c ∧
      ListName prm sp src f pt xs i ed c := by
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
  have fired := own_execRow_finishes r listRow_called ran
  obtain ⟨e, listed, enters, places, next⟩ : ∃ e, listedExpr pi.scope xs i second = some e ∧
      Operand prm src pt.fn e ctl ∧ dests = [listSlot act i] ∧
      resume = { pt with phase := afterListed xs.length i } := by
    cases returns with
    | body => exact fired
    | host =>
      obtain ⟨e, listed, host, dest, next⟩ := fired
      exact ⟨e, listed, host, by rw [dest], next⟩
  rw [sc] at listed
  rw [named] at enters
  have origin : (∃ entry args, Enters prm src f.name false e entry args) ∨
      ∃ fn, CallsHost prm src f.name e fn := by
    cases returns with
    | body => exact .inl ⟨_, _, enters⟩
    | host => exact .inr ⟨_, HostRow.calls enters⟩
  obtain ⟨name, names, entryAt⟩ := returns.names enters
  obtain ⟨e', dc, other, decl, byDecl⟩ := (symEdges_stage stands stage edge).2.1 c called
  obtain rfl := Option.some.inj (listed.symm.trans other)
  refine ⟨?_, places, next, ?_⟩
  · rw [byDecl.callee, (names_declared names decl).2]
    exact entryAt
  apply stage_call_lands caller stands edge called stage
  obtain ⟨_, rfl, _⟩ := stage_facts stage
  exact listed_declared listed origin decl

end Kernel.DescribeProof.CallLanding
