import Whitefoot.DescribeProof.EntryCalls
import Whitefoot.DescribeProof.Forms.Coded

/-!
# The shape of a call's row (part L8, #2154)

The first row of a statement that evaluates a call of a function of the source
(`RowCall`) is `callRow` of that call, or `updateRow` where the statement
updates in place [OP-12] (`stmtRow_calls`, `stmtRow_updates`), and one that
starts a call is `startRow` (`stmtRow_starts`). The source has no place for
such a row to go on at, or none that fits, only where the row stops itself, for
a reason that is none of an operation's (`Leads`).
-/

namespace Kernel.DescribeProof.CallShape

open EntryCalls
open RootTypes (letParts one_among found_prod)

variable {Q : Type} {mk : SourcePt → List Passed → Q} {prm : RowParams} {src : Source} {info : PosLookup}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {act : ActId} {f : SourceFn} {pi : PosInfo} {s e : Tree}
  {g : SourceFn} {as : List (String × Tree)}

/-- The row is one of `C`, or stops itself for a reason that is none of an
operation's. -/
def Leads (C : Row Q → Prop) (row : Row Q) : Prop :=
  C row ∨ ∃ why, row = .outside why ∧ stuckOwner why ≠ some .operations

/-- The row of a start: the arguments' values, then a context at the entry of
the function, with the walk that releases a result no binding takes [WAIT-3]. -/
def startRow (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (g : SourceFn) (as : List (String × Tree)) (dest : Option Place)
    (resume : Option Q) : Row Q :=
  withArgs prm src act scope fuel as fun args =>
    match ownedAll (args.map (·.2)) with
    | none => .outside "a starting call's argument that is a reference"
    | some _ =>
      match resume with
      | some r =>
        let (e, passed) := entryWith g
        let walk := if dest.isNone then prm.resultRelease pt g else none
        .finish (.start (mk e passed) args dest r walk)
      | none => .outside whyNormalExit

/-! ## Expressions that are no other call -/

theorem spawn_call (h : spawnOf prm src e = some (g, as)) : callOf prm src e = none := by
  obtain ⟨ck, call⟩ := SourceStarts.spawnOf_marked h
  obtain ⟨kids, marks⟩ := SourceStarts.spawnCall_shape call
  unfold callOf
  split
  · next ck' kids' =>
    obtain rfl : ck = ck' := by
      rw [kids] at kids'
      simpa using kids'
    simp [marks]
  · rfl

theorem instance_call {who : String} {marked : Option String} {t : CallTarget} {ts : List Tree}
    (h : instanceOf? prm src who marked e = some (t, ts)) : callOf prm src e = none := by
  unfold instanceOf? at h
  split at h
  · next ck kids =>
    split at h
    · cases h
    · split at h
      · next n callee =>
        unfold callOf
        split
        · next ck' kids' =>
          obtain rfl : ck = ck' := by
            rw [kids] at kids'
            simpa using kids'
          split
          · rfl
          · simp [callee]
        · rfl
      · cases h
  · cases h

theorem through_call {p : Tree} (h : scrutineeThrough? e = some p) : callOf prm src e = none := by
  unfold scrutineeThrough? at h
  unfold callOf
  split at h
  · next kids => simp [kids]
  · next kids => simp [kids]
  · cases h

theorem tail_call {ts : List Tree} (h : tailArgs prm src f e = some ts) : callOf prm src e = none := by
  unfold tailArgs at h
  unfold callOf
  split at h
  · next ck kids =>
    split at h
    · next marked => simp [marked]
    · cases h
  · cases h

theorem let_form {k x : String} (kind : s.prod = "let_stmt") (h : formOf s = some (k, x)) :
    x = "tuple" ∨ x = "destructure" := by
  cases s with
  | leaf _ => cases h
  | node p kids =>
    have kind : p = "let_stmt" := kind
    subst kind
    simp only [formOf] at h
    repeat' split at h
    all_goals first
      | (cases h; exact .inl rfl)
      | (cases h; exact .inr rfl)
      | cases h

theorem target_expr {who : String} {u : TargetUpdate} (h : targetUpdateOf? prm src who s = some u) :
    ∃ e, s.kids.find? (·.prod == "expr") = some e ∧ callOf prm src e = none := by
  unfold targetUpdateOf? at h
  split at h
  · next t a rest found =>
    obtain ⟨e, expr, called⟩ := Option.bind_eq_some_iff.1 found
    exact ⟨e, expr, instance_call called⟩
  · cases h

/-! ## The one expression -/

/-- A `let` that takes a value apart evaluates no expression that is a call. -/
theorem no_place (kind : s.prod = "let_stmt")
    (one : s.prod = "let_stmt" → (RootTypes.among letParts s.kids).length ≤ 1) {p : Tree}
    (place : s.kids.find? (·.prod == "place") = some p)
    (at_ : RowCall s e) : False := by
  have is := found_prod place
  have mem := List.mem_of_find?_eq_some place
  have side : letParts.contains p.prod = true := by
    rw [is]
    decide
  have no : ∀ k ∈ s.kids, letParts.contains k.prod = true → k.prod ≠ "place" → False := by
    intro k hk sided other
    obtain rfl := one_among (one kind) hk mem sided side
    exact other is
  cases at_ with
  | tuple _ _ call =>
    have is := found_prod call
    exact no _ (List.mem_of_find?_eq_some call) (by rw [is]; decide) (by rw [is]; decide)
  | value _ form _ =>
    obtain ⟨mem, is⟩ := value_side form
    exact no _ mem (by rcases is with is | is <;> rw [is] <;> decide) (by rcases is with is | is <;> rw [is] <;> decide)
  | bound _ _ right _ =>
    have is := found_prod right
    exact no _ (List.mem_of_find?_eq_some right) (by rw [is]; decide) (by rw [is]; decide)
  | passed _ _ right _ =>
    have is := found_prod right
    exact no _ (List.mem_of_find?_eq_some right) (by rw [is]; decide) (by rw [is]; decide)
  | tested other => rcases other with other | other | other | other <;> simp [kind] at other
  | assigned other => simp [kind] at other
  | given other => simp [kind] at other
  | alone other => simp [kind] at other
  | returned other => simp [kind] at other

/-- The row of `C` for a statement whose one expression is `e`. -/
theorem leads_call {scope : List (String × String)} {fuel : Nat} (same : ∀ y, RowCall s y → y = e)
    (call : callOf prm src e = some (g, as)) {y : Tree} (at_ : RowCall s y) {g' : SourceFn} {as' : List (String × Tree)}
    (call' : callOf prm src y = some (g', as')) {dests : List Place} {resume : Option Q} :
    Leads (fun row : Row Q => ∃ dests resume, row = callRow mk prm src act scope fuel g as dests resume)
      (callRow mk prm src act scope fuel g' as' dests resume) := by
  obtain rfl := same y at_
  rw [call] at call'
  cases call'
  exact .inl ⟨_, _, rfl⟩

theorem leads_none (same : ∀ y, RowCall s y → y = e) (call : callOf prm src e = some (g, as)) {y : Tree}
    (at_ : RowCall s y) (none_ : callOf prm src y = none) {P : Prop} : P := by
  obtain rfl := same y at_
  rw [call] at none_
  cases none_

/-- A row that stops itself for a reason of the source's. -/
local macro "stops" : tactic => `(tactic| exact .inr ⟨_, rfl, by decide +kernel⟩)

set_option maxHeartbeats 4000000 in
/-- The first row of a statement that evaluates a call of a function of the
source evaluates its arguments and enters the function, but for an update in
place. -/
theorem stmtRow_calls (one : pi.stmt.prod = "let_stmt" → (RootTypes.among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowCall pi.stmt e) (call : callOf prm src e = some (g, as))
    (plain : pi.stmt.prod = "set_stmt" → updateOf prm src pi.stmt = none) :
    Leads (fun row => ∃ dests resume, row = callRow mk prm src act pi.scope pi.fuel g as dests resume)
      (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) := by
  have same : ∀ y, RowCall pi.stmt y → y = e := fun y aty => rowCall_same one aty at_
  have through : scrutineeThrough? e = none := by
    cases h : scrutineeThrough? e with
    | none => rfl
    | some p =>
      rw [through_call h] at call
      cases call
  by_cases kind : pi.stmt.prod = "let_stmt"
  · simp only [stmtRow, Formed.early0, kind, BEq.rfl, ↓reduceIte]
    repeat' first
      | stops
      | exact (no_place kind one (by assumption) at_).elim
      | exact leads_call same call (.tuple kind (by simp only [*, Option.map_some]) (by assumption)) (by assumption)
      | exact leads_call same call (.value kind (by assumption) (by assumption)) (by assumption)
      | exact leads_call same call (.bound kind (by assumption) (by assumption) (by assumption)) (by assumption)
      | exact leads_call same call (.passed kind (by assumption) (by assumption) (by assumption)) (by assumption)
      | exact leads_none same call (.tuple kind (by simp only [*, Option.map_some]) (by assumption)) (by assumption)
      | exact leads_none same call (.value kind (by assumption) (by assumption)) (by assumption)
      | exact leads_none same call (.value kind (by assumption) (by assumption)) (through_call (by assumption))
      | exact leads_none same call (.bound kind (by assumption) (by assumption) (by assumption)) (by assumption)
      | exact leads_none same call (.passed kind (by assumption) (by assumption) (by assumption)) (by assumption)
      | exact absurd (show (0 == 1) = true by assumption) (by decide)
      | split
      | dsimp only
  · cases at_ with
    | tuple other => exact absurd other kind
    | value other => exact absurd other kind
    | bound other => exact absurd other kind
    | passed other => exact absurd other kind
    | tested other expr =>
      rcases other with other | other | other | other
      · simp only [stmtRow, Formed.early0, other, expr, call, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
      · simp only [stmtRow, Formed.early0, other, expr, through, call, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
      · simp only [stmtRow, Formed.early0, other, expr, call, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
      · simp only [stmtRow, Formed.early0, other, ↓reduceIte]
        stops
    | assigned other expr =>
      have update := plain other
      have target : targetUpdateOf? prm src name pi.stmt = none := by
        cases h : targetUpdateOf? prm src name pi.stmt with
        | none => rfl
        | some u =>
          obtain ⟨y, expr', none_⟩ := target_expr h
          obtain rfl := Option.some.inj (expr.symm.trans expr')
          rw [call] at none_
          cases none_
      simp only [stmtRow, Formed.early0, other, update, target, expr, call, BEq.rfl, ↓reduceIte]
      exact .inl ⟨_, _, rfl⟩
    | given other expr =>
      cases init : enclosingInit f.body pos with
      | none =>
        simp only [stmtRow, Formed.early0, other, init, ↓reduceIte]
        stops
      | some found =>
        obtain ⟨q, x⟩ := found
        simp only [stmtRow, Formed.early0, other, init, expr, call, Nat.reduceBEq, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
    | alone other kids =>
      cases discards : prm.discarded ⟨name, pos, 0, caller⟩ g with
      | none =>
        simp only [stmtRow, Formed.early0, other, kids, call, discards, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
      | some walks =>
        simp only [stmtRow, Formed.early0, other, kids, call, discards, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
    | returned other exprs =>
      have tail : tailArgs prm src f e = none := by
        cases h : tailArgs prm src f e with
        | none => rfl
        | some ts =>
          rw [tail_call h] at call
          cases call
      simp only [stmtRow, Formed.early0, other, exprs, tail, call, BEq.rfl, Bool.true_or, ↓reduceIte]
      exact .inl ⟨_, _, rfl⟩

/-- A sole marked self call joins before evaluating its arguments
when there are whole-statement starts. The joined row goes directly
to argument evaluation with the same scope and the actual phase. -/
theorem stmtRow_tail {args : List Tree}
    (kind : pi.stmt.prod = "return_stmt") (sole : pi.stmt.kids.filter (·.prod == "expr") = [e])
    (resolved : tailArgs prm src f e = some args) (outside : (atomicAround f.body pos).isSome = false) :
    stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi =
      (if startsWhole f.body then .finish (.join (mk ⟨name, pos, 16, caller⟩ []))
       else tailRow mk prm src info ⟨name, pos, 0, caller⟩ act pi.scope pi.fuel f args) ∧
    stmtRow mk prm src info ⟨name, pos, 16, caller⟩ act f pi =
      tailRow mk prm src info ⟨name, pos, 16, caller⟩ act pi.scope pi.fuel f args := by
  have early : (leavePhase 0 ≤ 16) = False := eq_false (by decide)
  simp [stmtRow, Formed.early0, early, kind, sole, resolved, outside]

/-- The first row of an update in place takes the value of its target, evaluates
the other arguments and enters the function. -/
theorem stmtRow_updates {u : UpdateCall} (kind : pi.stmt.prod = "set_stmt") (update : updateOf prm src pi.stmt = some u) :
    ∃ resume, stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi =
      updateRow mk prm src act pi.scope pi.fuel u resume := by
  simp only [stmtRow, Formed.early0, kind, update, BEq.rfl, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The first row of a statement that starts a call of a function of the source
evaluates its arguments and starts the function. -/
theorem stmtRow_starts (one : pi.stmt.prod = "let_stmt" → (RootTypes.among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowStart pi.stmt e) (spawn : spawnOf prm src e = some (g, as))
    (plain : pi.stmt.prod = "let_stmt" → (formOf pi.stmt).any (·.2 == "tuple") = false) :
    Leads (fun row => ∃ dest resume,
        row = startRow mk prm src ⟨name, pos, 0, caller⟩ act pi.scope pi.fuel g as dest resume)
      (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) := by
  have call := spawn_call spawn
  have at' := at_.call
  cases at_ with
  | alone kind kids =>
    simp only [stmtRow, Formed.early0, kind, kids, call, spawn, ↓reduceIte]
    exact .inl ⟨_, _, rfl⟩
  | bound kind form right expr =>
    have tuple := plain kind
    have place : pi.stmt.kids.find? (·.prod == "place") = none := by
      cases h : pi.stmt.kids.find? (·.prod == "place") with
      | none => rfl
      | some p => exact (no_place kind one h at').elim
    cases shape : formOf pi.stmt with
    | none =>
      simp only [stmtRow, Formed.early0, kind, shape, form, right, expr, call, spawn, Nat.reduceBEq,
        Bool.false_eq_true, ↓reduceIte]
      exact .inl ⟨_, _, rfl⟩
    | some x =>
      obtain ⟨k, form'⟩ := x
      rw [shape] at tuple
      obtain rfl : form' = "destructure" := (let_form kind shape).resolve_left (by simpa using tuple)
      simp only [stmtRow, Formed.early0, kind, shape, place, ↓reduceIte]
      stops

/-! ## Instances of library and host functions -/

section Target

variable {t : CallTarget} {ts : List Tree}

/-- An unmarked call of an instance is none of the other forms a row
distinguishes. -/
theorem instance_unmarked {who : String} (h : instanceOf? prm src who none e = some (t, ts)) (g : SourceFn) :
    callOf prm src e = none ∧ spawnOf prm src e = none ∧ objectOf prm src e = none ∧
      scrutineeThrough? e = none ∧ tailArgs prm src g e = none := by
  have call := instance_call h
  unfold instanceOf? at h
  split at h
  · next ck kids =>
    split at h
    · cases h
    · next marks =>
      split at h
      · next n callee =>
        have tail : hasLeaf ck "musttail" = false := by
          cases m : hasLeaf ck "musttail" with
          | false => rfl
          | true => exact absurd (by simp [m]) marks
        have spawn : hasLeaf ck "spawn" = false := by
          cases m : hasLeaf ck "spawn" with
          | false => rfl
          | true => exact absurd (by simp [m]) marks
        refine ⟨call, ?_, ?_, ?_, ?_⟩
        · unfold spawnOf spawnCall?
          simp [kids, spawn]
        · unfold objectOf
          simp [kids, tail, spawn, callee]
        · unfold scrutineeThrough?
          simp [kids]
        · unfold tailArgs
          simp [kids, tail]
      · cases h
  · cases h

/-- The row calls the instance `t` with the operands `ts`. -/
abbrev CallsTarget (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source) (act : ActId) (pi : PosInfo)
    (t : CallTarget) (ts : List Tree) (row : Row Q) : Prop :=
  Leads (fun row => ∃ dest resume, row = targetRow mk prm src act pi.scope pi.fuel t ts dest resume) row

private theorem bound_target {rhs : Tree} (kind : pi.stmt.prod = "let_stmt") (shape : formOf pi.stmt = none)
    (form : valueForm? pi.stmt = none) (right : pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (inst : instanceOf? prm src name none e = some (t, ts)) :
    CallsTarget mk prm src act pi t ts (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) := by
  obtain ⟨call, spawn, obj, _, _⟩ := instance_unmarked inst f
  simp only [stmtRow, Formed.early0, kind, shape, form, right, expr, call, spawn, obj, inst, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte]
  exact .inl ⟨_, _, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The first row of an ordinary call of an instance evaluates its operands
and passes them. The remaining rows of a list are read separately. -/
theorem stmtRow_calls_target (one : pi.stmt.prod = "let_stmt" → (RootTypes.among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowCall pi.stmt e) (inst : instanceOf? prm src name none e = some (t, ts))
    (plain : pi.stmt.prod = "set_stmt" → targetUpdateOf? prm src name pi.stmt = none) :
    CallsTarget mk prm src act pi t ts (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) := by
  have same : ∀ y, RowCall pi.stmt y → y = e := fun y aty => rowCall_same one aty at_
  obtain ⟨call, spawn, obj, through, tail⟩ := instance_unmarked inst f
  by_cases kind : pi.stmt.prod = "let_stmt"
  · cases shape : formOf pi.stmt with
    | some x =>
      obtain ⟨k, form⟩ := x
      rcases let_form kind shape with rfl | rfl
      · cases found : pi.stmt.kids.find? (·.prod == "call") with
        | none =>
          simp only [stmtRow, Formed.early0, kind, shape, found, BEq.rfl, ↓reduceIte]
          stops
        | some c =>
          have eq := same _ (.tuple kind (by rw [shape]; rfl) found)
          rw [← eq] at call inst
          simp only [stmtRow, Formed.early0, kind, shape, found, call, inst, Option.bind_some, BEq.rfl, ↓reduceIte]
          exact .inl ⟨_, _, rfl⟩
      · cases place : pi.stmt.kids.find? (·.prod == "place") with
        | none =>
          simp only [stmtRow, Formed.early0, kind, shape, place, ↓reduceIte]
          stops
        | some p => exact (no_place kind one place at_).elim
    | none =>
      cases at_ with
      | tuple _ form =>
        rw [shape] at form
        cases form
      | value _ form expr =>
        simp only [stmtRow, Formed.early0, kind, shape, form, expr, through, call, obj, inst, BEq.rfl, ↓reduceIte]
        first
          | exact .inl ⟨_, _, rfl⟩
          | (split <;> exact .inl ⟨_, _, rfl⟩)
      | bound _ form right expr => exact bound_target kind shape form right expr inst
      | passed _ form right expr =>
        cases ord : pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") with
        | some other =>
          cases ex : other.kids.find? (·.prod == "expr") with
          | none =>
            simp only [stmtRow, Formed.early0, kind, shape, form, ord, ex, Nat.reduceBEq, Bool.false_eq_true,
              ↓reduceIte]
            stops
          | some y => exact bound_target kind shape form ord ex (by rw [same y (.bound kind form ord ex)]; exact inst)
        | none =>
          simp only [stmtRow, Formed.early0, kind, shape, form, ord, right, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
          exact .inl ⟨_, _, rfl⟩
      | tested other => rcases other with other | other | other | other <;> simp [kind] at other
      | assigned other => simp [kind] at other
      | given other => simp [kind] at other
      | alone other => simp [kind] at other
      | returned other => simp [kind] at other
  · cases at_ with
    | tuple other => exact absurd other kind
    | value other => exact absurd other kind
    | bound other => exact absurd other kind
    | passed other => exact absurd other kind
    | tested other expr =>
      rcases other with other | other | other | other
      · simp only [stmtRow, Formed.early0, other, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
      · simp only [stmtRow, Formed.early0, other, expr, through, call, obj, inst, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
      · simp only [stmtRow, Formed.early0, other, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
      · simp only [stmtRow, Formed.early0, other, ↓reduceIte]
        stops
    | assigned other expr =>
      have target := plain other
      have update : updateOf prm src pi.stmt = none := by
        unfold updateOf
        simp only [expr, Option.bind_some, call]
      simp only [stmtRow, Formed.early0, other, update, target, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
      exact .inl ⟨_, _, rfl⟩
    | given other expr =>
      cases init : enclosingInit f.body pos with
      | none =>
        simp only [stmtRow, Formed.early0, other, init, ↓reduceIte]
        stops
      | some found =>
        obtain ⟨q, x⟩ := found
        simp only [stmtRow, Formed.early0, other, init, expr, call, obj, inst, Nat.reduceBEq, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        exact .inl ⟨_, _, rfl⟩
    | alone other kids =>
      simp only [stmtRow, Formed.early0, other, kids, call, spawn, obj, inst, ↓reduceIte]
      exact .inl ⟨_, _, rfl⟩
    | returned other exprs =>
      simp only [stmtRow, Formed.early0, other, exprs, tail, call, obj, inst, BEq.rfl, Bool.true_or, ↓reduceIte]
      exact .inl ⟨_, _, rfl⟩

/-- The first row of an update by an instance takes the old value of its
target before the other operands. -/
theorem stmtRow_updates_target {u : TargetUpdate} (kind : pi.stmt.prod = "set_stmt")
    (none_ : updateOf prm src pi.stmt = none) (update : targetUpdateOf? prm src name pi.stmt = some u) :
    ∃ resume, stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi =
      targetUpdateRow mk prm src act pi.scope pi.fuel u resume := by
  simp only [stmtRow, Formed.early0, kind, none_, update, BEq.rfl, ↓reduceIte]
  exact ⟨_, rfl⟩

end Target

theorem stmtRow_starts_target {t : CallTarget} {ts : List Tree} (one : pi.stmt.prod = "let_stmt" → (RootTypes.among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowStart pi.stmt e) (spawn : spawnOf prm src e = none)
    (inst : instanceOf? prm src name (some "spawn") e = some (t, ts))
    (plain : pi.stmt.prod = "let_stmt" → (formOf pi.stmt).any (·.2 == "tuple") = false) :
    Leads (fun row => ∃ dest resume,
        row = startTargetRow mk prm src act pi.scope pi.fuel t ts dest resume)
      (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) := by
  obtain ⟨ck, marked⟩ := SourceStarts.instance_call inst
  have call := SourceStarts.callOf_none (prm := prm) (src := src) marked
  have obj := SourceStarts.objectOf_none (prm := prm) (src := src) marked
  have unmarked := SourceStarts.instanceOf_unmarked (prm := prm) (src := src) (caller := name) marked
  have at' := at_.call
  cases at_ with
  | alone kind kids =>
    simp only [stmtRow, Formed.early0, kind, kids, call, spawn, obj, unmarked, inst, ↓reduceIte]
    exact .inl ⟨_, _, rfl⟩
  | bound kind form right expr =>
    have tuple := plain kind
    have place : pi.stmt.kids.find? (·.prod == "place") = none := by
      cases h : pi.stmt.kids.find? (·.prod == "place") with
      | none => rfl
      | some p => exact (no_place kind one h at').elim
    cases shape : formOf pi.stmt with
    | none =>
      simp only [stmtRow, Formed.early0, kind, shape, form, right, expr, call, spawn, obj, unmarked, inst, Nat.reduceBEq,
        Bool.false_eq_true, ↓reduceIte]
      exact .inl ⟨_, _, rfl⟩
    | some x =>
      obtain ⟨k, form'⟩ := x
      rw [shape] at tuple
      obtain rfl : form' = "destructure" := (let_form kind shape).resolve_left (by simpa using tuple)
      simp only [stmtRow, Formed.early0, kind, shape, place, ↓reduceIte]
      stops

end Kernel.DescribeProof.CallShape
