import Whitefoot.ReferenceWrites

/-! # Ordinary outer frames

A single result can be returned immediately or saved across the release
of the local bindings. The saved result is private to the return row.
The row that takes it back can only remove it or read it. -/

namespace Kernel.ReferenceRoots

def outerGo (ctl : Control SourcePt) : Prop :=
  ReferenceControls.localGo ctl ∨ (∃ q : SourcePt, ∃ ends rel,
    ctl = .scopeExit ends rel q ∧ q.phase = 4) ∨ ∃ results, ctl = .ret results

def OuterRow (code : SiteCode) (a : ActId) (row : Row SourcePt) : Prop :=
  Keeps code none a row ∧ RowFinishes outerGo row

namespace OuterRow

variable {code : SiteCode} {a : ActId} {prm : RowParams} {src : Source}
  {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {e : Tree}

theorem outside (why : String) : OuterRow code a (.outside why) :=
  ⟨Keeps.outside _, .outside _⟩

theorem ret (vs : List Owned) : OuterRow code a (.finish (.ret vs)) :=
  ⟨Keeps.finish _, .finish _ (.inr (.inr ⟨_, rfl⟩))⟩

theorem release {ends : List String} {rel : List (Place × (Owned → List ObjId))}
    {q : SourcePt} (phase : q.phase = 4) : OuterRow code a (.finish (.scopeExit ends rel q)) :=
  ⟨Keeps.finish _, .finish _ (.inr (.inl ⟨_, _, _, rfl, phase⟩))⟩

theorem save {name : String} {h : Held} {row : Row SourcePt}
    (absent : outsideOutputs code name = true) (rest : OuterRow code a row) :
    OuterRow code a (.write (.binding a name) h row) :=
  ⟨Keeps.write (fun out => (outsideOutputs.absent absent out).elim) rest.1, .write _ _ _ rest.2⟩

theorem eval {scope : List (String × String)} {fuel : Nat} {k : Held → Row SourcePt}
    (checked : noExchange prm src e = true) (rest : ∀ h, OuterRow code a (k h)) :
    OuterRow code a (withExpr prm src a scope fuel e k) :=
  ⟨Keeps.expression checked (fun h => (rest h).1), RowFinishes.of_withExpr fun h => (rest h).2⟩

theorem take {ps : List (Place × Option Bool)} {k : List Held → Row SourcePt}
    (rest : ∀ hs, OuterRow code a (k hs)) : OuterRow code a (takeHeld ps k) := by
  refine ⟨?_, RowFinishes.of_takeHeld fun hs => (rest hs).2⟩
  induction ps generalizing k with
  | nil => exact (rest []).1
  | cons pair ps ih =>
    obtain ⟨p, copy⟩ := pair
    rw [takeHeld]
    cases copy with
    | none => exact Keeps.outside _
    | some copy =>
      cases copy with
      | true => exact Keeps.read fun _ => ih fun _ => rest _
      | false => exact Keeps.consume fun _ => ih fun _ => rest _

theorem fourth (phase : pt.phase = 4) :
    OuterRow code a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  simp only [stmtRow, phase, show ¬ leavePhase 0 ≤ 4 from by decide, ↓reduceIte]
  apply take
  intro hs
  split
  · exact ret _
  · exact outside _

theorem result (kind : pi.stmt.prod = "return_stmt") (start : pt.phase = 0)
    (one : fn.results.length = 1) (single : pi.stmt.kids.filter (·.prod == "expr") = [e])
    (tail : tailArgs prm src fn e = none)
    (plain : ReferenceControls.expression prm src pt.fn e = true)
    (checked : noExchange prm src e = true)
    (atomic : atomicAround fn.body pt.pos = none) (whole : startsWhole fn.body = false)
    (temp : outsideOutputs code (hiddenName "ret0" pt.pos) = true) :
    OuterRow code a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
  obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
  simp only [stmtRow, start, kind, show ¬ leavePhase 0 ≤ 0 from by decide, ↓reduceIte,
    single, beq_self_eq_true, Bool.true_or, tail, call, object, instance_, atomic,
    Option.isSome_none, whole, Bool.false_eq_true, one, show List.range 1 = [0] from rfl,
    List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, writeAll]
  apply eval checked
  intro h
  repeat' first
    | exact outside _
    | exact ret _
    | exact save temp (release rfl)
    | split

#print axioms fourth
#print axioms result

end OuterRow
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

open ReferenceControls

def returnChecked (code : SiteCode) (fn : SourceFn) (p : SPos) (pi : PosInfo) : Bool :=
  let prm := code.base.params
  let src := code.base.source
  match pi.stmt.kids.filter (·.prod == "expr") with
  | [e] =>
    (partMove? pi.scope pi.stmt).isNone && fn.results.length == 1 &&
    (tailArgs prm src fn e).isNone && expression prm src fn.name e &&
    noExchange prm src e && (atomicAround fn.body p).isNone && !startsWhole fn.body &&
    outsideOutputs code (hiddenName "ret0" p) &&
    afterEdge fn p 0 (followingWith fn.body p) &&
    afterEdge fn p (leavePhase 0) (testEdge fn.body p pi.stmt pi.next 0) &&
    afterEdge fn p (leavePhase 1) (testEdge fn.body p pi.stmt pi.next 1)
  | _ => false

def outerChecked (code : SiteCode) (roots : List String) : Bool :=
  code.base.source.fns.all fun fn => (bodyPositions fn.body).all fun p =>
    (posInfo fn p).all fun pi =>
      if pi.stmt.prod = "return_stmt" then returnChecked code fn p pi
      else statement code.base.params code.base.source fn.name fn p pi &&
        writesChecked code roots code.base.params code.base.source p pi

namespace OuterRow

variable {code : SiteCode} {roots : List String} {a : ActId} {pt : SourcePt}
  {fn : SourceFn} {pi : PosInfo} {row : Row SourcePt}

theorem localEdge (keep : Keeps code none a row) (go : RowFinishes localGo row) :
    OuterRow code a row := ⟨keep, go.mono fun _ h => .inl h⟩

theorem returning (kind : pi.stmt.prod = "return_stmt")
    (name : fn.name = pt.fn) (ok : returnChecked code fn pt.pos pi = true)
    (stage : phase pt.phase = true ∨ pt.phase = 4)
    (known : code.base.source.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi)
    (plain : pt.caller = none) :
    OuterRow code a (sourceRowOf code.base.params code.base.source posInfo pt a) := by
  unfold returnChecked at ok
  dsimp only at ok
  split at ok
  · rename_i e single
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, Bool.not_eq_true', name] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨move, one⟩, tail⟩, expr⟩, safe⟩, atomic⟩, whole⟩, temp⟩, _⟩, left⟩, right⟩ := ok
    have list : listStage? code.base.params code.base.source pt.fn pi.stmt pt.phase = none := by
      simp [listStage?, kind, single]
    simp only [sourceRowOf, sourceRowWith, plain, known, info, list, move]
    simp only [phase, Bool.or_eq_true, beq_iff_eq] at stage
    rcases stage with ((start | first) | second) | last
    · exact result kind start one single tail expr safe atomic whole temp
    · simp only [stmtRow, first, Nat.le_refl, ↓reduceIte, Nat.sub_self]
      exact localEdge Keeps.edgeKeeps (edge_go left)
    · simp only [stmtRow, second, show leavePhase 0 ≤ leavePhase 1 from by decide, ↓reduceIte,
        show leavePhase 1 - leavePhase 0 = 1 from rfl]
      exact localEdge Keeps.edgeKeeps (edge_go right)
    · exact fourth last
  · cases ok

end OuterRow
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

open ReferenceControls

namespace OuterRow

variable {code : SiteCode} {roots : List String} {a : ActId} {pt : SourcePt}
  {fn : SourceFn} {pi : PosInfo}

theorem statementRow (homes : Homes roots a pt) (plain : pt.caller = none)
    (known : code.base.source.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi)
    (stage : phase pt.phase = true ∨ pt.phase = 4)
    (ok : statement code.base.params code.base.source pt.fn fn pt.pos pi = true)
    (checked : writesChecked code roots code.base.params code.base.source pt.pos pi = true) :
    OuterRow code a (sourceRowOf code.base.params code.base.source posInfo pt a) := by
  rcases stage with ordinary | fourthPhase
  · have keep := Keeps.source homes ok checked known info plain ordinary
    rw [show pt.inside = none by simp [SourcePt.inside, plain]] at keep
    exact localEdge keep (ReferenceControls.source ok known info plain ordinary)
  · have facts := ok
    simp only [statement, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none] at facts
    have move := facts.1.1.1.1.1
    have list : listStage? code.base.params code.base.source pt.fn pi.stmt pt.phase = none := by
      simp [listStage?, fourthPhase]
    simp only [sourceRowOf, sourceRowWith, plain, known, info, list, move]
    exact fourth fourthPhase

theorem plainRow (rows : code.hasRunRows = true) (checked : outerChecked code roots = true)
    (homes : Homes roots a pt) (plain : pt.caller = none)
    (stage : Allowed code pt ∨ pt.phase = 4) :
    OuterRow code a (code.plainRow pt a) := by
  have noLoop : code.isLoop pt.fn pt.pos = false := by
    cases h : code.isLoop pt.fn pt.pos with
    | false => rfl
    | true =>
      obtain ⟨s, mem, test⟩ := List.any_eq_true.mp h
      have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows s mem)).1
      simp [form] at test
  unfold SiteCode.plainRow
  cases known : code.base.source.fn? pt.fn with
  | none =>
    simp only [sourceRowOf, sourceRowWith, plain, known]
    exact outside _
  | some fn =>
    simp only [noLoop, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have name : fn.name = pt.fn := eq_of_beq (List.find?_some known)
    have all := List.all_eq_true.mp checked fn (List.mem_of_find?_eq_some known)
    cases info : posInfo fn pt.pos with
    | none =>
      split
      · rename_i leaving
        obtain ⟨s, mem, test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp leaving).2
        simp only [Bool.and_eq_true, beq_iff_eq] at test
        obtain ⟨⟨same, form⟩, pos⟩ := test
        have positions := SiteCode.hasRunRows.rows rows s mem fn (by rw [same]; exact known)
        rw [form] at positions
        obtain ⟨t, atPos⟩ := positions _ (List.mem_of_elem_eq_true pos)
        simp [posInfo, atPos] at info
      · simp only [sourceRowOf, sourceRowWith, plain, known, info]
        exact outside _
    | some pi =>
      have check := List.all_eq_true.mp all pt.pos (mem_bodyPositions_of_info info)
      rw [info, Option.all_some] at check
      split
      · apply localEdge Keeps.edgeKeeps
        apply edge_go
        split at check
        · unfold returnChecked at check
          dsimp only at check
          split at check
          · simp only [Bool.and_eq_true] at check
            exact check.1.1.2
          · cases check
        · simp only [statement, Bool.and_eq_true] at check
          exact check.1.1.1.1.2
      · rename_i notLeave
        have valid : phase pt.phase = true ∨ pt.phase = 4 := by
          rcases stage with (ordinary | ⟨leave, group⟩) | last
          · exact .inl ordinary
          · exact (notLeave (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr leave, group⟩)).elim
          · exact .inr last
        split at check
        · rename_i kind
          exact returning kind name check valid known info plain
        · rw [name] at check
          obtain ⟨ok, writes⟩ := Bool.and_eq_true_iff.mp check
          exact statementRow homes plain known info valid ok writes

#print axioms plainRow

end OuterRow
end Kernel.ReferenceRoots
