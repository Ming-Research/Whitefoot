module

public import Whitefoot.DescribeProof.DeclaredCalls
public import Whitefoot.DescribeProof.Forms.Writing

/-!
# A statement resumed with nothing left to write (part L8, #2122)

A call can return to phase 1 of its statement only to leave the scopes the
statement's end leaves (`stmtContinuation`): what it returned is in its place
already. A binding, a result list and an in-place update then go on by the one
edge of the point.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof.Formed

section Resumed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {acc : List RowEvent}

/-- A binding whose value a call has written. -/
theorem let_after_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none) (value : valueForm? pi.stmt = none)
    (passes : propagated? pi.stmt = none) {rhs : Tree}
    (right : pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, value, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body pos) (fun _ h => by cases h) ?_ ?_ begun
  · simp [stmtEdges, early1, test, kind, passes, form]
  · simp [stmtRow, early1, kind, form, value, right, next]

/-- A result list whose values a call has written, each to its own binding. -/
theorem list_after_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") {k : String} (form : formOf pi.stmt = some (k, "tuple"))
    (value : valueForm? pi.stmt = none) (passes : propagated? pi.stmt = none)
    (source : ((pi.stmt.kids.find? (·.prod == "call")).bind fun c =>
      instanceOf? (R.params src) (R.source src) name none (.node "expr" [c])) = none)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, value, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body pos) (fun _ h => by cases h) ?_ ?_ begun
  · have named : fn.name = name := row.named.symm
    cases find : pi.stmt.kids.find? (·.prod == "call") with
    | none => simp [stmtEdges, early1, test, kind, passes, form, find]
    | some c =>
      simp only [find, Option.bind_some] at source
      cases decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) name (.node "expr" [c]) with
      | none => simp [stmtEdges, early1, test, kind, passes, form, find, named, decl]
      | some dc =>
        rcases DescribeProof.declared_cases decl with
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, inst, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
        · simp [stmtEdges, early1, test, kind, passes, form, find, named, decl]
        · rw [source] at inst
          cases inst
        · simp [stmtEdges, early1, test, kind, passes, form, find, named, decl]
  · simp [stmtRow, early1, kind, form, source, next]

/-- An in-place update whose call has written its target. -/
theorem update_after_takes (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "set_stmt")
    (update : (updateOf (R.params src) (R.source src) pi.stmt).isSome = true ∨
      (targetUpdateOf? (R.params src) (R.source src) name pi.stmt).isSome = true)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, kind]
  have next : pi.next = followingWith fn.body pos := row.next
  have named : fn.name = name := row.named.symm
  refine jump_takes row.toAtPoint (hidden := []) (target := followingWith fn.body pos) (fun _ h => by cases h) ?_ ?_ begun
  · rcases update with update | update <;> simp [stmtEdges, early1, test, kind, named, update]
  · cases first : updateOf (R.params src) (R.source src) pi.stmt with
    | some u => simp [stmtRow, early1, kind, first, next]
    | none =>
      rw [first] at update
      obtain ⟨u, second⟩ := Option.isSome_iff_exists.1 (update.resolve_left Bool.false_ne_true)
      simp [stmtRow, early1, kind, first, second, next]

end Resumed

end FormsProof

end Kernel
