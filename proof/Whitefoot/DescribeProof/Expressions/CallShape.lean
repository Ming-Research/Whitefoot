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
