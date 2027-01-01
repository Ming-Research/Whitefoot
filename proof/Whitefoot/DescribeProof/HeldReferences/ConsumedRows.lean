module

public import Whitefoot.DescribeProof.HeldReferences.CallTakes

/-!
# The row of a call moves out what its arguments' acts do

A row that enters a body or calls the host first evaluates the arguments of
one of its statement's calls (`stmtRow_called`). So it consumes a binding's
place on each way there, where the evaluation of an argument does
(`sourceRow_take`). A row's other ends, and its later phases, make no call.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open CallEdges EntryCalls

/-- The row ends by entering a body in its own strand, or by calling the host. -/
def Entering {P : Type} : Control P → Prop
  | .call .. | .host .. => True
  | _ => False

/-! ## What a row passes on before a call -/

section Pass

variable {P : Type} {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}
  {p : Place} {Q : Control P → Prop}

theorem past_atom {n : Tree} {k : Held → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (withAtom prm src act scope fuel n k) := (Takes.operands.operands prm src act scope fuel).1 n k k h

theorem past_place {n : Tree} {k : KeyedPlace → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (withPlace prm src act scope fuel n k) := (Takes.operands.operands prm src act scope fuel).2.1 n k k h

theorem past_atoms {ns : List Tree} {k : List Held → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (withAtoms prm src act scope fuel ns k) := Takes.operands.atoms prm src act scope fuel ns k k h

theorem past_args {as : List (String × Tree)} {k : List (String × Held) → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (withArgs prm src act scope fuel as k) := Takes.operands.args prm src act scope fuel as k k h

theorem past_ite {x : Prop} [Decidable x] {a b : Row P} (yes : Takes p Q a) (no : Takes p Q b) :
    Takes p Q (if x then a else b) := by
  split
  · exact yes
  · exact no

theorem past_writes {writes : List (Place × Held)} {next : Row P} (h : Takes p Q next) :
    Takes p Q (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w _ ih =>
    obtain ⟨q, v⟩ := w
    exact .write q v _ ih

theorem past_result {r : Except String Owned} {k : Held → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (fromResult r k) := by
  cases r with
  | ok v => exact h (.owned v)
  | error why => exact .outside why

theorem past_handles {ps : List Tree} {k : List ObjId → Row P} (h : ∀ os, Takes p Q (k os)) :
    Takes p Q (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact h []
  | cons t ps ih =>
    rw [withHandles]
    refine past_place fun q => .read _ _ fun _ => ?_
    split
    · exact ih fun os => h (_ :: os)
    · exact .outside _

theorem past_expr {e : Tree} {k : Held → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _
    | exact h _
    | exact past_atom h
    | exact past_result h
    | exact .read _ _ fun _ => .read _ _ fun _ => .write _ _ _ (.write _ _ _ (h _))
    | (apply past_atoms; intro)
    | split

theorem past_exprs {es : List Tree} {k : List Held → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil => exact h []
  | cons e es ih =>
    rw [withExprs]
    apply past_expr
    intro
    apply ih
    exact fun _ => h _

theorem past_one {q : Place} {copy : Option Bool} {k : Held → Row P} (h : ∀ x, Takes p Q (k x)) :
    Takes p Q (takeOne q copy k) := by
  cases copy with
  | none => exact .outside _
  | some copy =>
    cases copy with
    | false => exact .consume _ _ h
    | true => exact .read _ _ h

theorem past_held {ps : List (Place × Option Bool)} {k : List Held → Row P} (h : ∀ hs, Takes p Q (k hs)) :
    Takes p Q (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact h []
  | cons e ps ih => exact past_one fun _ => ih fun _ => h _

theorem past_outcome {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (ok : ∀ x, Takes p Q (onOk x)) (err : ∀ h, Takes p Q (onErr h)) (h : Held) :
    Takes p Q (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split <;> first | exact ok _ | exact err _ | exact .outside _
  | ref _ => exact .outside _
  | range _ _ => exact .outside _

end Pass

/-! ## The first row of a statement -/

theorem not_set {s : Tree} {k : String} {X : Prop} (kind : s.prod = k) (ne : k ≠ "set_stmt") :
    s.prod = "set_stmt" → X := fun is => absurd (kind.symm.trans is) ne

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {pt : SourcePt} {act : ActId} {f : SourceFn}
  {pi : PosInfo} {p : Place}

set_option maxHeartbeats 8000000 in
theorem stmtRow_take (takes : StatementTakes ⟨prm, src, act, pi.scope, p, Entering⟩ pt.fn pi.stmt)
    (guard : ∀ e, GuardCall pt.phase pi.stmt e → CallTakes ⟨prm, src, act, guardScope pi pt, p, Entering⟩ pt.fn e) :
    Takes p Entering (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, Takes p Entering
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    Takes.of_finishes (RowFinishes.of_edge (fun _ h => h) fun _ _ _ _ h => h)
  have fromCall : ∀ {e : Tree} {g : SourceFn} {as : List (String × Tree)} {dests : List Place}
      {resume : Option SourcePt}, RowCall pi.stmt e →
      (pi.stmt.prod = "set_stmt" → updateOf prm src pi.stmt = none ∧ targetUpdateOf? prm src pt.fn pi.stmt = none) →
      callOf prm src e = some (g, as) →
      Takes p Entering (callRow (fun q _ => q) prm src act pi.scope pi.fuel g as dests resume) :=
    fun at_ other call => callRow_take (c := ⟨prm, src, act, pi.scope, p, Entering⟩)
      ((takes.calls _ at_ other).1 _ _ call) _
  have fromTarget : ∀ {e : Tree} {t : CallTarget} {as : List Tree} {dest : Place} {resume : Option SourcePt},
      RowCall pi.stmt e →
      (pi.stmt.prod = "set_stmt" → updateOf prm src pi.stmt = none ∧ targetUpdateOf? prm src pt.fn pi.stmt = none) →
      instanceOf? prm src pt.fn none e = some (t, as) →
      Takes p Entering (targetRow (fun q _ => q) prm src act pi.scope pi.fuel t as dest resume) :=
    fun at_ other call => targetRow_take (c := ⟨prm, src, act, pi.scope, p, Entering⟩)
      ((takes.calls _ at_ other).2.1 _ _ call) _
  have fromBound : ∀ {t : CallTarget} {as : List Tree} {dest : Place} {resume : Option SourcePt},
      pi.stmt.prod = "let_stmt" → (formOf pi.stmt).map (·.2) = some "tuple" →
      ((pi.stmt.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src pt.fn none (.node "expr" [c])) =
        some (t, as) →
      Takes p Entering (targetRow (fun q _ => q) prm src act pi.scope pi.fuel t as dest resume) := by
    intro t as dest resume kind form found
    obtain ⟨c, call, found⟩ := Option.bind_eq_some_iff.1 found
    exact fromTarget (.tuple kind form call) (not_set kind (by decide)) found
  have guarded : ∀ {g : Tree}, pi.stmt.prod = "atomic_stmt" → pt.phase = 2 →
      guardCall? prm src pt.fn pi.stmt = some g →
      CallTakes ⟨prm, src, act, guardScope pi pt, p, Entering⟩ pt.fn g :=
    fun kind two found => guard _ ⟨two, kind, (guardCall_facts found).1, (guardCall_facts found).2.1⟩
  simp only [stmtRow, routeReturn]
  refine past_ite jump ?_
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
    | with_reducible apply Takes.write
    | with_reducible apply past_writes
    | (with_reducible apply Takes.consume; intro)
    | (with_reducible apply Takes.read; intro)
    | (with_reducible apply past_args; intro)
    | (with_reducible apply past_place; intro)
    | (with_reducible apply past_handles; intro)
    | (with_reducible apply past_atom; intro)
    | (with_reducible apply past_expr; intro)
    | (with_reducible apply past_exprs; intro)
    | (with_reducible apply past_held; intro)
    | (with_reducible apply past_one; intro)
    | (with_reducible apply past_outcome <;> intro)
    | (with_reducible show Takes _ _ (callRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact fromCall (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.value (by assumption) (by assumption) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.tested (.inl (by assumption)) (by assumption))
             (not_set (k := "if_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.tested (.inr (.inl (by assumption))) (by assumption))
             (not_set (k := "match_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.tested (.inr (.inr (.inl (by assumption)))) (by assumption))
             (not_set (k := "value_if") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.assigned (by assumption) (by assumption))
             (fun _ => ⟨by assumption, by assumption⟩) (by assumption)
         | exact fromCall (.given (by assumption) (by assumption))
             (not_set (k := "give_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.alone (by assumption) (by assumption))
             (not_set (k := "expr_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromCall (.returned (by assumption) (by assumption))
             (not_set (k := "return_stmt") (by assumption) (by decide)) (by assumption)
         | exact callRow_take (c := ⟨prm, src, act, guardScope pi pt, p, Entering⟩)
             ((guarded (by assumption) (by assumption) (by assumption)).1 _ _ (by assumption)) _)
    | (with_reducible show Takes _ _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact fromTarget (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.value (by assumption) (by assumption) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (not_set (k := "let_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.tested (.inl (by assumption)) (by assumption))
             (not_set (k := "if_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.tested (.inr (.inl (by assumption))) (by assumption))
             (not_set (k := "match_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.tested (.inr (.inr (.inl (by assumption)))) (by assumption))
             (not_set (k := "value_if") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.assigned (by assumption) (by assumption))
             (fun _ => ⟨by assumption, by assumption⟩) (by assumption)
         | exact fromTarget (.given (by assumption) (by assumption))
             (not_set (k := "give_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.alone (by assumption) (by assumption))
             (not_set (k := "expr_stmt") (by assumption) (by decide)) (by assumption)
         | exact fromTarget (.returned (by assumption) (by assumption))
             (not_set (k := "return_stmt") (by assumption) (by decide)) (by assumption)
         | exact targetRow_take (c := ⟨prm, src, act, guardScope pi pt, p, Entering⟩)
             ((guarded (by assumption) (by assumption) (by assumption)).2.1 _ _ (by assumption)) _
         | exact fromBound (by assumption) (by simp only [*, Option.map_some]) (by assumption))
    | (with_reducible show Takes _ _ (updateRow _ _ _ _ _ _ _ _)
       exact updateRow_take (c := ⟨prm, src, act, pi.scope, p, Entering⟩) _
         (takes.updates (by assumption) _ (by assumption)))
    | (with_reducible show Takes _ _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact targetUpdateRow_take (c := ⟨prm, src, act, pi.scope, p, Entering⟩) _
         (takes.targets (by assumption) _ (by assumption)))
    | (with_reducible show Takes _ _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact Takes.of_finishes (RowFinishes.of_startTargetRow fun _ _ _ _ _ h => h))
    | (with_reducible show Takes _ _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact Takes.of_finishes (RowFinishes.of_tailRow fun _ _ h => h))
    | (with_reducible show Takes _ _ (ObjectOp.apply _ _ _ _)
       exact Takes.of_finishes (finishes_apply (fun _ _ _ h => h) fun _ h => h))
    | (with_reducible refine .finish _ ?_
       exact fun h => h)
    | dsimp only
    | split

/-! ## The row at a point -/

theorem listRow_take {es : List Tree} {i : Nat} {second : Bool}
    (takes : ∀ e names, ListedIn pi.scope pt.pos es i second e names →
      CallTakes ⟨prm, src, act, names, p, Entering⟩ pt.fn e) :
    Takes p Entering (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · rename_i e there
    have value : ∀ (scope : List (String × String)) (e' : Tree) (next : SourcePt),
        ListedIn pi.scope pt.pos es i second e' scope → Takes p Entering
          (match callOf prm src e' with
          | some (g, as) => callRow (fun q _ => q) prm src act scope pi.fuel g as [listSlot act i] (some next)
          | none =>
            match instanceOf? prm src pt.fn none e' with
            | some (t, as) => targetRow (fun q _ => q) prm src act scope pi.fuel t as (listSlot act i) (some next)
            | none =>
              match objectOf prm src e' with
              | some (op, [a]) => withAtom prm src act scope pi.fuel a fun h => op.apply h (listSlot act i) next
              | some _ => .outside "an object's creation or share with other than one argument"
              | none => withExpr prm src act scope pi.fuel e' fun h =>
                  .write (listSlot act i) h (.finish (.goto next))) := by
      intro scope e' next listed
      split
      · rename_i g as call
        exact callRow_take (c := ⟨prm, src, act, scope, p, Entering⟩) ((takes _ _ listed).1 _ _ call) _
      · split
        · rename_i t as found
          exact targetRow_take (c := ⟨prm, src, act, scope, p, Entering⟩) ((takes _ _ listed).2.1 _ _ found) _
        · split
          · exact past_atom fun _ => Takes.of_finishes (finishes_apply (fun _ _ _ h => h) fun _ h => h)
          · exact .outside _
          · exact past_expr fun _ => .write _ _ _ (.finish _ fun h => h)
    dsimp only
    split
    · rename_i whole
      exact value pi.scope e _ ⟨e, there, .inl ⟨whole, rfl, rfl⟩⟩
    · rename_i m whole
      split
      · rename_i second_
        exact value _ _ _ ⟨e, there, .inr ⟨m, whole, second_, rfl, rfl⟩⟩
      · exact Takes.of_finishes ((holdRow_quiet (ph := 0)).mono fun c h is => by
          cases c <;> first | exact h.elim | exact is.elim)

theorem quiet_take {ph : Nat} {row : Row SourcePt} (h : RowFinishes (BeginsNone ph) row) : Takes p Entering row :=
  Takes.of_finishes (h.mono fun c h is => by cases c <;> first | exact h.elim | exact is.elim)

/-- The row at a point with an edge takes the place before it calls, where the
call of the statement it evaluates does. -/
theorem sourceRow_take {s0 : Tree} (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some f)
    (named : pt.fn = f.name) (stands : stmtAt f.body pt.pos = some s0)
    (phase : listStage? prm src f.name s0.stmt pt.phase = none → (pt.phase = 0 ∨ CallEdges.TransferAt prm src f pt s0) ∨
      laterAt s0.stmt.prod pt.phase = true ∨
        pt.phase = afterPartMove ∧ (partMove? (scopeAt f pt.pos) s0.stmt).isSome = true ∨ AtGuard pt s0.stmt)
    (row : listStage? prm src f.name s0.stmt pt.phase = none → ∀ s names, RowedIn f pt s0 s names →
      StatementTakes ⟨prm, src, act, names, p, Entering⟩ f.name s)
    (stage : ∀ es i second, listStage? prm src f.name s0.stmt pt.phase = some (es, i, second) →
      ∀ e names, ListedIn (scopeAt f pt.pos) pt.pos es i second e names →
        CallTakes ⟨prm, src, act, names, p, Entering⟩ f.name e) :
    Takes p Entering (sourceRowOf prm src posInfo pt act) := by
  by_cases joined : CallEdges.TransferAt prm src f pt s0
  · obtain ⟨_, _, _, _, _, _, _, _, row⟩ := joined.row caller fn_ stands act
    rw [row]
    exact Takes.of_finishes (RowFinishes.of_tailRow fun _ _ h => h)
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f pt.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt f pt.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  unfold sourceRowOf sourceRowWith
  simp only [caller, fn_, info]
  cases staged : listStage? prm src pt.fn pi.stmt pt.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    dsimp only
    rw [st, named] at staged
    refine listRow_take fun e names listed => ?_
    rw [named]
    exact stage es i second staged e names (sc ▸ listed)
  | none =>
    dsimp only
    rw [st, named] at staged
    have phase := (phase staged).imp_left fun first => first.resolve_right joined
    have row := row staged
    cases moved : partMove? pi.scope pi.stmt with
    | none =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      rcases phase with zero | later | ⟨_, moves⟩ | at_guard
      · refine stmtRow_take ?_ fun _ guard => absurd (zero.symm.trans guard.1) (by decide)
        rw [named, st, sc]
        exact row _ _ (.inl ⟨zero, moved', rfl, rfl⟩)
      · exact quiet_take (stmtRow_quiet (by rw [st]; exact later))
      · rw [moved'] at moves
        cases moves
      · have kind : pi.stmt.prod = "atomic_stmt" := by rw [st]; exact at_guard.2
        refine stmtRow_take ⟨fun e at_ _ => (rowCall_plain at_ kind).elim,
          fun is => absurd (kind.symm.trans is) (by decide), fun is => absurd (kind.symm.trans is) (by decide)⟩
          fun e guard => ?_
        obtain ⟨_, _, found, expr⟩ := guard
        rw [st] at found
        have takes := row _ _ (.inr (.inr ⟨at_guard, e, found, expr, rfl, rfl⟩))
        unfold guardScope
        rw [named, st, sc]
        exact takes.calls e (guardTest_call expr) fun is => absurd is (by decide)
    | some m =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      split
      · exact quiet_take (holdRow_quiet (ph := 0))
      · next notZero =>
        rcases phase with zero | later | ⟨eleven, _⟩ | guard
        · exact absurd zero notZero
        · have other : pt.phase ≠ afterPartMove := fun h => later_eleven (h ▸ later)
          refine quiet_take (stmtRow_quiet ?_)
          show laterAt m.stmt.prod (if pt.phase = afterPartMove then 0 else pt.phase) = true
          rw [ite_eq_right other, Formed.partMove_prod moved']
          exact later
        · refine stmtRow_take ?_ fun _ guard => absurd ((ite_eq_left eleven).symm.trans guard.1) (by decide)
          show StatementTakes ⟨prm, src, act, m.names pt.pos ++ pi.scope, p, Entering⟩ pt.fn m.stmt
          rw [named, sc]
          exact row _ _ (.inr (.inl ⟨eleven, m, moved', rfl, rfl⟩))
        · exact (Kernel.partMove_not_atomic moved' ((Formed.partMove_prod moved').trans guard.2)).elim

end Rows

end Kernel.DescribeProof.HeldReferences
