module

public import Whitefoot.DescribeProof.Expressions.OperationShape
public import Whitefoot.DescribeProof.Forms.ArmEdges
public import Whitefoot.RowStops

/-!
# After an operation the caller's row applies (part L8, #2122)

A statement that evaluates an operation goes on in the same row with its
result. Except where it assigns the result, whose target may have subscripts,
or returns it, nothing after the operation stops for an operation's reason
(`stmtRow_operates_rests`). The same holds of any expression the row
evaluates itself (`stmtRow_applies_rests`).
-/

@[expose] public section


namespace Kernel.DescribeProof.CallShape

open EntryCalls
open RootTypes (among letParts)

variable {Q : Type}

/-- However the row goes on, it stops for no operation's reason. -/
def Rests (row : Row Q) : Prop :=
  RowEnds (fun _ => True) (fun why => stuckOwner why ≠ some .operations) row

theorem rests_outside {why : String} (h : stuckOwner why ≠ some .operations) : Rests (Q := Q) (.outside why) :=
  .outside why h

theorem rests_finish {c : Control Q} : Rests (.finish c) := .finish c trivial

theorem rests_write {p : Place} {v : Held} {next : Row Q} (h : Rests next) : Rests (.write p v next) :=
  .write p v next h

theorem rests_writeAll {next : Row Q} (h : Rests next) : ∀ ws : List (Place × Held), Rests (writeAll ws next)
  | [] => h
  | (_, _) :: rest => rests_write (rests_writeAll h rest)

theorem rests_edge {mk : SourcePt → List Passed → Q} {prm : RowParams} {info : PosLookup} {f : SourceFn}
    {act : ActId} {pos : SPos} {phase : Nat} {established own : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} :
    Rests (edge mk prm info f act pos phase established target first own) := by
  unfold edge
  repeat' first
    | exact rests_outside (by decide +kernel)
    | exact rests_finish
    | split
    | dsimp only

/-- Such a row's stop is none of an operation's. -/
theorem Rests.apart {P : Type} {row : Row P} (h : Rests row) {r : StrandReach} {t : Store} {acc : List RowEvent}
    {why : String} (ran : execRow r row t acc = .stuck why) : stuckOwner why ≠ some .operations := by
  rcases h.stuck ran with apart | owner
  · exact apart
  · rw [owner]
    decide

variable {s e : Tree} {prm : RowParams} {src : Source} {ck : List Tree} {op : String}

private theorem no_propagation (none_ : propagated? s = none) {rhs : Tree}
    (right : s.kids.find? (·.prod == "propagate_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) : False := by
  unfold propagated? at none_
  rw [right, Option.bind_some, expr] at none_
  cases none_

local macro "stops" : tactic => `(tactic| exact .inr ⟨_, rfl, by decide +kernel⟩)

local macro "rests" : tactic => `(tactic|
  repeat' first
    | exact rests_outside (by decide +kernel)
    | exact rests_outside (FormsProof.selected_error (by assumption))
    | exact rests_finish
    | exact rests_edge
    | refine rests_write ?_
    | refine rests_writeAll ?_ _
    | split
    | dsimp only)

/-- An expression the row evaluates itself: it enters no function, starts no
context, makes no object and forms no reference to match on. -/
structure Applied (prm : RowParams) (src : Source) (caller : String) (e : Tree) : Prop where
  call : callOf prm src e = none
  object : objectOf prm src e = none
  instance_ : ∀ mark, instanceOf? prm src caller mark e = none
  through : scrutineeThrough? e = none
  spawn : spawnOf prm src e = none

theorem Applied.of_operation {caller : String} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm src (.node "call" ck) = .operation op) : Applied prm src caller e where
  call := by simp [callOf, kids, resolved]
  object := by simp [objectOf, kids, resolved]
  instance_ := by
    intro mark
    simp [instanceOf?, kids, resolved]
  through := by simp [scrutineeThrough?, kids]
  spawn := by
    unfold spawnOf
    split
    · next cs h =>
      have eq : ck = cs := by simpa using kids.symm.trans (SourceStarts.spawnCall_shape h).1
      subst cs
      rw [resolved]
    · rfl

set_option maxHeartbeats 8000000 in
/-- Where a statement's first expression is evaluated by the row itself, the
row evaluates it first. Nothing said of the rest of the row allows an
operation's reason, where the statement neither returns nor propagates the
value and assigns none. -/
theorem stmtRow_applies_rests {mk : SourcePt → List Passed → Q} {info : PosLookup}
    {name : String} {pos : SPos} {caller : Option SiteCaller} {act : ActId} {f : SourceFn} {pi : PosInfo}
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowCall pi.stmt e) (applied : Applied prm src name e)
    (stays : pi.stmt.prod ≠ "return_stmt") (settles : propagated? pi.stmt = none) :
    Leads (fun row => ∃ k, row = withExpr prm src act pi.scope pi.fuel e k ∧
        (pi.stmt.prod ≠ "set_stmt" → ∀ h, Rests (k h)))
      (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) := by
  obtain ⟨call, obj, inst, through, spawn⟩ := applied
  by_cases kind : pi.stmt.prod = "let_stmt"
  · have same : ∀ {y}, RowCall pi.stmt y → y = e := fun here => rowCall_same one here at_
    simp only [stmtRow, Formed.early0, kind, BEq.rfl, ↓reduceIte]
    repeat' first
      | stops
      | exact (no_propagation settles (by assumption) (by assumption)).elim
      | (refine .inl ⟨_, rfl, fun _ h => ?_⟩; rests; done)
      | exact (no_place kind one (by assumption) at_).elim
      | exact absurd (show (0 == 1) = true by assumption) (by decide)
      | (rename_i c pick
         have eq := same (.tuple kind (by simp only [*, Option.map_some]) pick)
         simp only [pick, Option.bind_some, eq, call, inst])
      | (have eq := same (.value kind (by assumption) (by assumption))
         simp only [eq, through, call, obj, inst])
      | (have eq := same (.bound kind (by assumption) (by assumption) (by assumption))
         simp only [eq, call, spawn, obj, inst])
      | split
      | dsimp only
  · cases at_ with
    | tuple other | value other | bound other | passed other => exact absurd other kind
    | tested other expr =>
      rcases other with other | other | other | other
      · simp only [stmtRow, Formed.early0, other, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
        refine .inl ⟨_, rfl, fun _ h => ?_⟩
        rests
      · simp only [stmtRow, Formed.early0, other, expr, through, call, obj, inst, BEq.rfl, ↓reduceIte]
        refine .inl ⟨_, rfl, fun _ h => ?_⟩
        rests
      · simp only [stmtRow, Formed.early0, other, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
        refine .inl ⟨_, rfl, fun _ h => ?_⟩
        rests
      · simp only [stmtRow, Formed.early0, other, ↓reduceIte]
        stops
    | assigned other expr =>
      have update : updateOf prm src pi.stmt = none := by simp [updateOf, expr, call]
      have target : targetUpdateOf? prm src name pi.stmt = none := by simp [targetUpdateOf?, expr, inst]
      simp only [stmtRow, Formed.early0, other, update, target, expr, call, obj, inst, BEq.rfl, ↓reduceIte]
      exact .inl ⟨_, rfl, fun no => absurd rfl no⟩
    | given other expr =>
      cases init : enclosingInit f.body pos with
      | none =>
        simp only [stmtRow, Formed.early0, other, init, ↓reduceIte]
        stops
      | some found =>
        obtain ⟨q, x⟩ := found
        simp only [stmtRow, Formed.early0, other, init, expr, call, obj, inst, Nat.reduceBEq, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        refine .inl ⟨_, rfl, fun _ h => ?_⟩
        rests
    | alone other cs =>
      simp only [stmtRow, Formed.early0, other, cs, call, spawn, obj, inst, ↓reduceIte]
      refine .inl ⟨_, rfl, fun _ h => ?_⟩
      rests
    | returned other _ => exact absurd other stays

/-- `stmtRow_operates`, with what is said of the rest of the row where the
statement neither returns the result nor propagates it. -/
theorem stmtRow_operates_rests {mk : SourcePt → List Passed → Q} {info : PosLookup}
    {name : String} {pos : SPos} {caller : Option SiteCaller} {act : ActId} {f : SourceFn} {pi : PosInfo}
    (one : pi.stmt.prod = "let_stmt" → (among letParts pi.stmt.kids).length ≤ 1)
    (at_ : RowCall pi.stmt e) (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm src (.node "call" ck) = .operation op)
    (stays : pi.stmt.prod ≠ "return_stmt") (settles : propagated? pi.stmt = none) :
    Leads (fun row => ∃ k, row = withExpr prm src act pi.scope pi.fuel e k ∧
        (pi.stmt.prod ≠ "set_stmt" → ∀ h, Rests (k h)))
      (stmtRow mk prm src info ⟨name, pos, 0, caller⟩ act f pi) :=
  stmtRow_applies_rests one at_ (.of_operation kids resolved) stays settles

#print axioms stmtRow_operates_rests

end Kernel.DescribeProof.CallShape
