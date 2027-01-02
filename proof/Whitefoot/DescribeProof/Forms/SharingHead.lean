module

public import Whitefoot.DescribeProof.Forms.SecondRow

/-!
# The opening points of the sharing group (part L8, #2123)

A statement that has moved a part executes its rewritten expression on the
second row. An object in a result list only belongs here at the first
expression, before any part move. Keep the position, expression and slot
information from the classification together for the row proofs.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

private theorem sharing_kind {caller : String} {s : Tree} (group : openingGroup prm sp src caller s = .sharing) :
    s.prod = "atomic_stmt" ∨
      ∃ e ∈ rowExprs s, (∃ op args, objectOf prm src e = some (op, args)) ∨
        ∃ callee args, startedCall? prm src caller e = some (callee, args) := by
  unfold openingGroup at group
  dsimp only at group
  split at group
  · next made =>
    obtain ⟨e, mem, one⟩ := List.any_eq_true.mp made
    refine .inr ⟨e, mem, ?_⟩
    rw [Bool.or_eq_true] at one
    rcases one with object | start
    · obtain ⟨⟨op, args⟩, eq⟩ := Option.isSome_iff_exists.mp object
      exact .inl ⟨op, args, eq⟩
    · obtain ⟨⟨callee, args⟩, eq⟩ := Option.isSome_iff_exists.mp start
      exact .inr ⟨callee, args, eq⟩
  · split at group
    · cases group
    split at group
    · cases group
    split at group
    all_goals first
      | exact .inl (by assumption)
      | (cases group; done)
      | skip
    repeat' split at group
    all_goals cases group

/-- The alternatives retain the written expression map and the bindings
which the second row must end. -/
inductive SharingHead (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (fn : SourceFn) (pt : SourcePt) (s0 : Tree) : Prop
  | atomic : pt.phase = 0 → s0.stmt.prod = "atomic_stmt" → SharingHead prm sp src fn pt s0
  | expression {pi : PosInfo} {rd : ActReads σ} {fuel : Nat} {written : Tree → Tree} {gone : List String}
      (row : OpenAt prm sp src fn pt s0 pi rd fuel written gone) (e : Tree) (mem : e ∈ rowExprs pi.stmt)
      (makes : (∃ op args, objectOf prm src e = some (op, args)) ∨
        ∃ callee args, startedCall? prm src pt.fn e = some (callee, args)) :
      SharingHead prm sp src fn pt s0
  | listed (e : Tree) (rest : List Tree) (op : ObjectOp) (args : List Tree) (first : pt.phase = 0)
      (stage : listStage? prm src pt.fn s0.stmt 0 = some (e :: rest, 0, false))
      (whole : partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) = none)
      (object : objectOf prm src e = some (op, args)) :
      SharingHead prm sp src fn pt s0

private theorem head_of_open {pi : PosInfo} {rd : ActReads σ} {fuel : Nat} {written : Tree → Tree}
    {gone : List String} (row : OpenAt prm sp src fn pt s0 pi rd fuel written gone)
    (group : openingGroup prm sp src pt.fn pi.stmt = .sharing) : SharingHead prm sp src fn pt s0 := by
  rcases sharing_kind group with atomic | ⟨e, mem, makes⟩
  · have kind := row.kind.symm.trans atomic
    rcases row.either with ⟨first, _⟩ | ⟨_, _, moved, _⟩
    · exact .atomic first kind
    · have no : partMove? (scopeAt fn pt.pos) s0.stmt = none := by
        simp [partMove?, endedOwners, rowExprs, kind]
      rw [no] at moved
      cases moved
  · exact .expression row e mem makes

/-- At both possible opening phases use the very same group as the
statement or the first result expression selected by the point. -/
theorem sharing_head (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 0 ∨ pt.phase = afterPartMove)
    (group : pointGroup prm sp src pt = .sharing) : SharingHead prm sp src fn pt s0 := by
  obtain ⟨pi, info, stmt, scope, _⟩ := position_info stands
  unfold pointGroup at group
  simp only [fn_, Option.bind_some, info, stmt, scope] at group
  cases listed : listStage? prm src pt.fn s0.stmt pt.phase with
  | none =>
    rw [listed] at group
    cases moved : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt with
    | none =>
      simp only [moved] at group
      rcases phase with first | second
      · rw [statementMove_at_zero first listed] at moved
        obtain ⟨i, row⟩ := open_first (sp := sp) caller fn_ stands first listed moved
        apply head_of_open row
        rcases row.either with ⟨_, _, _, same, _⟩ | ⟨_, late, _⟩
        · rw [same]
          rw [first] at group
          exact group
        · rw [first] at late
          cases late
      · rw [second] at group
        cases group
    | some mv =>
      simp only [moved] at group
      rcases phase with first | second
      · simp [first] at group
      · obtain ⟨i, rd, fuel, row⟩ := open_second (sp := sp) caller fn_ stands second listed moved
        apply head_of_open row
        have same : i.stmt = mv.stmt := by
          rcases row.either with ⟨first, _⟩ | ⟨other, _, move, _, _, same, _⟩
          · rw [second] at first
            cases first
          · rw [statementMove_some moved] at move
            cases move
            exact same
        rw [same]
        rw [second] at group
        cases kind : openingGroup prm sp src pt.fn mv.stmt <;> simp [afterPartMove, kind] at group ⊢
  | some stage =>
    obtain ⟨es, i, other⟩ := stage
    simp only [listed] at group
    split at group
    · next first =>
      rw [first] at listed
      have shape : i = 0 ∧ other = false := by
        rw [listStage_eq] at listed
        dsimp only at listed
        split at listed
        · split at listed
          · simp only [↓reduceIte] at listed
            cases listed
            exact ⟨rfl, rfl⟩
          · cases listed
        · cases listed
      obtain ⟨rfl, rfl⟩ := shape
      cases es with
      | nil => cases group
      | cons e rest =>
        cases whole : partMove? (scopeAt fn pt.pos) (.node "return_stmt" [e]) with
        | some _ => simp [whole] at group
        | none =>
          cases made : objectOf prm src e with
          | none => simp [whole, made] at group
          | some pair =>
            obtain ⟨op, args⟩ := pair
            exact .listed e rest op args first listed whole made
    · cases group

end Kernel.FormsProof
