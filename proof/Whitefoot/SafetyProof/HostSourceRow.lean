module

public import Whitefoot.ReadProgram.HostEntries
public import Whitefoot.DescribeProof.RowCalls
public import Whitefoot.DescribeProof.Expressions.OperationShape

/-! # The occurrence a host row evaluates [GRAM-13, WIN-3]

A row that calls the host starts by evaluating the operands of one call of
its statement. The reader finds the same call at the point of the row. -/

@[expose] public section

namespace Kernel.MemberEntry

open DescribeProof OwedRows

/-- The control calls the host and goes on. -/
def CallsOut {P : Type} : Control P → Prop
  | .host .. => True
  | _ => False

/-- A row that can call the host is the evaluation of a call's operands, or
of an in-place update's. The expression, its names and its nesting bound are
those `evaluates` admits. -/
inductive HostEnters (prm : RowParams) (src : Source) (act : ActId) (caller : String)
    (evaluates : Tree → List (String × String) → Nat → Prop) : Row SourcePt → Prop
  | apart {row} (none : RowFinishes (fun c => ¬ CallsOut c) row) : HostEnters prm src act caller evaluates row
  | target {e scope fuel t as dest resume} (at_ : evaluates e scope fuel)
      (found : instanceOf? prm src caller none e = some (t, as)) :
      HostEnters prm src act caller evaluates
        (targetRow (fun q _ => q) prm src act scope fuel t as dest resume)
  | update {e scope fuel u a resume} (at_ : evaluates e scope fuel)
      (found : instanceOf? prm src caller none e = some (u.target, a :: u.rest))
      (place : updatedPlace? a = some (u.place, u.moves)) :
      HostEnters prm src act caller evaluates
        (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume)

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {pt : SourcePt} {act : ActId} {f : SourceFn}
  {pi : PosInfo} {caller : String} {scope : List (String × String)} {fuel : Nat}
  {evaluates other : Tree → List (String × String) → Nat → Prop} {row : Row SourcePt}

theorem HostEnters.mono (h : HostEnters prm src act caller evaluates row)
    (weaker : ∀ e scope fuel, evaluates e scope fuel → other e scope fuel) :
    HostEnters prm src act caller other row := by
  cases h with
  | apart none => exact .apart none
  | target at_ found => exact .target (weaker _ _ _ at_) found
  | update at_ found place => exact .update (weaker _ _ _ at_) found place

private theorem callRow_silent {g : SourceFn} {as : List (String × Tree)} {dests : List Place}
    {resume : Option SourcePt} :
    RowFinishes (fun c => ¬ CallsOut c) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  callRow_ends_at fun _ _ _ _ _ _ => id

private theorem updateRow_silent {u : UpdateCall} {resume : Option SourcePt} :
    RowFinishes (fun c => ¬ CallsOut c) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold updateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  have rest : ∀ v, RowFinishes (fun c : Control SourcePt => ¬ CallsOut c)
      (withArgs prm src act scope fuel u.rest fun args =>
        match resume with
        | some r =>
          let (e, passed) := entryWith u.fn
          .finish (.call ((fun q _ => q) e passed) (boundArgs u.fn.refParams ((u.param, v) :: args)) [q.place] r)
        | none => .outside whyNormalExit) := by
    intro v
    refine RowFinishes.of_withArgs fun args => ?_
    cases resume with
    | none => exact .outside _
    | some r => exact .finish _ id
  split
  · exact .consume _ _ rest
  · exact .read _ _ rest

private theorem targetUpdate_found {s : Tree} {u : TargetUpdate}
    (found : targetUpdateOf? prm src caller s = some u) :
    ∃ e a, s.kids.find? (·.prod == "expr") = some e ∧
      instanceOf? prm src caller none e = some (u.target, a :: u.rest) ∧
      updatedPlace? a = some (u.place, u.moves) := by
  unfold targetUpdateOf? at found
  split at found
  · rename_i called
    obtain ⟨e, expr, called⟩ := Option.bind_eq_some_iff.1 called
    split at found
    · obtain ⟨⟨_, _⟩, place, eq⟩ := Option.map_eq_some_iff.1 found
      cases eq
      exact ⟨e, _, expr, called, place⟩
    · cases found
  · cases found

/-- The expressions of a statement's own row. -/
def FirstCall (pi : PosInfo) (e : Tree) (scope : List (String × String)) (fuel : Nat) : Prop :=
  RowCall pi.stmt e ∧ pi.stmt.prod ≠ "value_match" ∧ scope = pi.scope ∧ fuel = pi.fuel

private theorem stands {e : Tree} {k : String} (call : RowCall pi.stmt e) (kind : pi.stmt.prod = k)
    (ne : k ≠ "value_match") : FirstCall pi e pi.scope pi.fuel :=
  ⟨call, kind ▸ ne, rfl, rfl⟩

private theorem boundTarget_enters {t : CallTarget} (kind : pi.stmt.prod = "let_stmt")
    (form : (formOf pi.stmt).map (·.2) = some "tuple") {ts : List Tree}
    (found : ((pi.stmt.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src caller none (.node "expr" [c])) =
      some (t, ts)) {dest : Place} {resume : Option SourcePt} :
    HostEnters prm src act caller (FirstCall pi)
      (targetRow (fun q _ => q) prm src act pi.scope pi.fuel t ts dest resume) := by
  obtain ⟨c, call, found⟩ := Option.bind_eq_some_iff.1 found
  exact .target (stands (.tuple kind form call) kind (by decide)) found

private theorem update_enters {u : TargetUpdate} (kind : pi.stmt.prod = "set_stmt")
    (found : targetUpdateOf? prm src caller pi.stmt = some u) {resume : Option SourcePt} :
    HostEnters prm src act caller (FirstCall pi)
      (targetUpdateRow (fun q _ => q) prm src act pi.scope pi.fuel u resume) := by
  obtain ⟨e, a, expr, called, place⟩ := targetUpdate_found found
  exact .update (stands (.assigned kind expr) kind (by decide)) called place

private theorem either {c : Prop} [Decidable c] {a b : Row SourcePt}
    (yes : c → HostEnters prm src act caller evaluates a) (no : ¬ c → HostEnters prm src act caller evaluates b) :
    HostEnters prm src act caller evaluates (if c then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

set_option maxHeartbeats 8000000 in
theorem stmtRow_hosts :
    HostEnters prm src act pt.fn (FirstCall pi) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes (fun c => ¬ CallsOut c)
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => id) fun _ _ _ _ => id
  simp only [stmtRow, routeReturn]
  refine either (fun _ => .apart jump) (fun _ => ?_)
  repeat' first
    | with_reducible exact .apart (.outside _)
    | with_reducible exact .apart jump
    | (with_reducible show HostEnters _ _ _ _ _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact .target (stands (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption) (by decide)) (by assumption)
         | exact .target (stands (.value (by assumption) (by assumption) (by assumption)) (by assumption) (by decide))
             (by assumption)
         | exact .target (stands (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption) (by decide)) (by assumption)
         | exact .target (stands (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption) (by decide)) (by assumption)
         | exact .target (stands (.tested (.inl (by assumption)) (by assumption)) (by assumption) (by decide))
             (by assumption)
         | exact .target (stands (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption) (by decide))
             (by assumption)
         | exact .target (stands (.tested (.inr (.inr (.inl (by assumption)))) (by assumption)) (by assumption)
             (by decide)) (by assumption)
         | exact .target (stands (.assigned (by assumption) (by assumption)) (by assumption) (by decide))
             (by assumption)
         | exact .target (stands (.given (by assumption) (by assumption)) (by assumption) (by decide))
             (by assumption)
         | exact .target (stands (.alone (by assumption) (by assumption)) (by assumption) (by decide))
             (by assumption)
         | exact .target (stands (.returned (by assumption) (by assumption)) (by assumption) (by decide))
             (by assumption)
         | exact boundTarget_enters (by assumption) (by simp only [*, Option.map_some]) (by assumption))
    | (with_reducible show HostEnters _ _ _ _ _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact update_enters (by assumption) (by assumption))
    -- Each other row with a known head reaches no host.
    | (with_reducible refine .apart ?_
       first
         | with_reducible exact callRow_silent
         | with_reducible exact updateRow_silent
         | with_reducible exact RowFinishes.of_tailRow fun _ _ => id
         | with_reducible exact RowFinishes.of_startTargetRow fun _ _ _ _ _ => id
         | with_reducible exact finishes_apply (fun _ _ _ => id) fun _ => id
         | with_reducible exact .finish _ id
         | with_reducible apply RowFinishes.write
         | with_reducible apply RowFinishes.of_writeAll
         | (with_reducible apply RowFinishes.consume; intro)
         | (with_reducible apply RowFinishes.read; intro)
         | (with_reducible apply RowFinishes.of_withArgs; intro)
         | (with_reducible apply RowFinishes.of_withPlace; intro)
         | (with_reducible apply RowFinishes.of_withHandles; intro)
         | (with_reducible apply RowFinishes.of_withAtom; intro)
         | (with_reducible apply RowFinishes.of_withExpr; intro)
         | (with_reducible apply RowFinishes.of_withExprs; intro)
         | (with_reducible apply RowFinishes.of_takeHeld; intro)
         | (with_reducible apply RowFinishes.of_takeOne; intro)
         | (with_reducible apply RowFinishes.of_propagateCont <;> intro))
    | with_reducible exact .outside _
    | with_reducible exact jump
    | with_reducible exact callRow_silent
    | with_reducible exact finishes_apply (fun _ _ _ => id) fun _ => id
    | with_reducible exact .finish _ id
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | dsimp only
    | split

private theorem holdRow_silent {m : PartMove} {second : Nat} :
    RowFinishes (fun c => ¬ CallsOut c) (holdRow (fun q _ => q) prm src pt act pi m second) :=
  holdRow_scope fun _ => id

/-- The expression of one stage of a result list. -/
def StageCall (pt : SourcePt) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool)
    (e : Tree) (scope : List (String × String)) (fuel : Nat) : Prop :=
  fuel = pi.fuel ∧ ∃ e₀, es[i]? = some e₀ ∧
    (partMove? pi.scope (.node "return_stmt" [e₀]) = none ∧ e = e₀ ∧ scope = pi.scope ∨
      ∃ m, partMove? pi.scope (.node "return_stmt" [e₀]) = some m ∧ second = true ∧
        e = (rowExprs m.stmt).headD e₀ ∧ scope = m.names pt.pos ++ pi.scope)

theorem listRow_hosts {es : List Tree} {i : Nat} {second : Bool} :
    HostEnters prm src act pt.fn (StageCall pt pi es i second)
      (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .apart (.outside _)
  · rename_i e₀ there
    have value : ∀ (scope : List (String × String)) (e : Tree) (next : SourcePt),
        StageCall pt pi es i second e scope pi.fuel → HostEnters prm src act pt.fn (StageCall pt pi es i second)
          (match callOf prm src e with
          | some (g, as) => callRow (fun q _ => q) prm src act scope pi.fuel g as [listSlot act i] (some next)
          | none =>
            match instanceOf? prm src pt.fn none e with
            | some (t, as) => targetRow (fun q _ => q) prm src act scope pi.fuel t as (listSlot act i) (some next)
            | none =>
              match objectOf prm src e with
              | some (op, [a]) => withAtom prm src act scope pi.fuel a fun h => op.apply h (listSlot act i) next
              | some _ => .outside "an object's creation or share with other than one argument"
              | none => withExpr prm src act scope pi.fuel e fun h =>
                  .write (listSlot act i) h (.finish (.goto next))) := by
      intro scope e next at_
      split
      · exact .apart callRow_silent
      · split
        · rename_i found
          exact .target at_ found
        · split
          · exact .apart (RowFinishes.of_withAtom fun _ => finishes_apply (fun _ _ _ => id) fun _ => id)
          · exact .apart (.outside _)
          · exact .apart (RowFinishes.of_withExpr fun _ => .write _ _ _ (.finish _ id))
    dsimp only
    split
    · rename_i whole
      exact value _ _ _ ⟨rfl, e₀, there, .inl ⟨whole, rfl, rfl⟩⟩
    · rename_i m whole
      split
      · rename_i later
        exact value _ _ _ ⟨rfl, e₀, there, .inr ⟨m, whole, later, rfl, rfl⟩⟩
      · exact .apart holdRow_silent

/-- At most one part of a binding statement holds its expression. -/
def OneSide (s : Tree) : Prop := s.prod = "let_stmt" → (RootTypes.among RootTypes.letParts s.kids).length ≤ 1

/-- A source row calls the host only after evaluating the expression the
reader selects at the same point. -/
theorem sourceRow_hosts (fn : src.fn? pt.fn = some f) (plain : pt.caller = none)
    (one : ∀ pi, posInfo f pt.pos = some pi → OneSide pi.stmt)
    (moved : ∀ pi m, posInfo f pt.pos = some pi → partMove? pi.scope pi.stmt = some m → OneSide m.stmt) :
    HostEnters prm src act pt.fn (fun e scope fuel => expressionAt prm src f pt = some (e, scope, fuel))
      (sourceRowOf prm src posInfo pt act) := by
  cases here : posInfo f pt.pos with
  | none =>
    simp only [sourceRowOf, sourceRowWith, plain, fn, here]
    exact .apart (.outside _)
  | some pi =>
    cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
    | some listed =>
      obtain ⟨es, i, second⟩ := listed
      simp only [sourceRowOf, sourceRowWith, plain, fn, here, stage]
      refine listRow_hosts.mono ?_
      rintro e scope fuel ⟨rfl, e₀, there, ⟨whole, rfl, rfl⟩ | ⟨m, whole, rfl, rfl, rfl⟩⟩
      · simp [expressionAt, here, stage, there, whole, guard]
      · simp [expressionAt, here, stage, there, whole, guard]
    | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowOf, sourceRowWith, plain, fn, here, stage, moves]
        refine stmtRow_hosts.mono ?_
        rintro e scope fuel ⟨call, outside, rfl, rfl⟩
        have first := CallShape.first_expression (one pi here) call outside
        simp [expressionAt, here, stage, moves, first]
      | some m =>
        by_cases start : pt.phase = 0
        · simp only [sourceRowOf, sourceRowWith, plain, fn, here, stage, moves, if_pos start]
          exact .apart holdRow_silent
        · have row := (stmtRow_hosts (prm := prm) (src := src) (info := posInfo) (act := act) (f := f)
            (pt := { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase })
            (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope })).mono
              (other := fun e scope fuel => expressionAt prm src f pt = some (e, scope, fuel)) (by
                rintro e scope fuel ⟨call, outside, rfl, rfl⟩
                have first := CallShape.first_expression (moved pi m here moves) call outside
                simp [expressionAt, here, stage, moves, start, first, guard])
          simp only [sourceRowOf, sourceRowWith, plain, fn, here, stage, moves, if_neg start]
          simpa only [plain] using row

end Rows

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.stmtRow_hosts
#print axioms Kernel.MemberEntry.sourceRow_hosts
