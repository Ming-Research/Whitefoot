import Whitefoot.ConcurrencyProof.OwedRows

/-!
# The call a source's row makes (part L8, #1992)

The row of a statement that enters a function of the source evaluates one of
the statement's expressions that calls it (`stmtRow_called`), which `RowCall`
lists by the statement's form, and enters it at its first point; a start
evaluates the marked call of a binding or an expression statement
(`RowStart`). Every other call or start enters a supplied definition, which no
function of the source is. A phase at which the statement goes on, after its
first row, makes no call (`stmtRow_quiet`), and neither does the row that ends
a part's owner (`holdRow_quiet`).
-/

namespace Kernel

namespace DescribeProof

/-- The expression `e` is one whose call the first row of the statement `s`
makes, by the statement's form. -/
inductive RowCall (s : Tree) : Tree → Prop
  | tuple {c : Tree} (kind : s.prod = "let_stmt") (form : (formOf s).map (·.2) = some "tuple")
      (call : s.kids.find? (·.prod == "call") = some c) : RowCall s (.node "expr" [c])
  | value {v e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = some v)
      (expr : v.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | bound {rhs e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
      (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | passed {rhs e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
      (right : s.kids.find? (·.prod == "propagate_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | tested {e : Tree} (kind : s.prod = "if_stmt" ∨ s.prod = "match_stmt" ∨ s.prod = "value_if")
      (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | assigned {e : Tree} (kind : s.prod = "set_stmt") (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | given {e : Tree} (kind : s.prod = "give_stmt") (expr : s.kids.find? (·.prod == "expr") = some e) : RowCall s e
  | alone {c : Tree} {rest : List Tree} (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest) :
      RowCall s (.node "expr" [c])
  | returned {e : Tree} (kind : s.prod = "return_stmt") (exprs : s.kids.filter (·.prod == "expr") = [e]) :
      RowCall s e

/-- The expression `e` is one whose marked call the first row of the
statement `s` starts. -/
inductive RowStart (s : Tree) : Tree → Prop
  | bound {rhs e : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = none)
      (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
      (expr : rhs.kids.find? (·.prod == "expr") = some e) : RowStart s e
  | alone {c : Tree} {rest : List Tree} (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest) :
      RowStart s (.node "expr" [c])

/-- A row's end that enters a function of the source enters, at its first
point, the one an expression of the statement calls or starts. -/
def Called (prm : RowParams) (src : Source) (s : Tree) : Control SourcePt → Prop
  | .call entry _ _ _ => src.fn? entry.fn = none ∨
      ∃ e g as, RowCall s e ∧ callOf prm src e = some (g, as) ∧ entry = entryOf g
  | .start entry _ _ _ _ => src.fn? entry.fn = none ∨
      ∃ e g as, RowStart s e ∧ spawnOf prm src e = some (g, as) ∧ entry = entryOf g
  | _ => True

/-- A row's end that begins no activation. -/
def BeginsNone : Control SourcePt → Prop
  | .call .. | .start .. => False
  | _ => True

section Parts

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat} {s e : Tree}
  {g : SourceFn} {as : List (String × Tree)}

theorem called_callRow (at_ : RowCall s e) (h : callOf prm src e = some (g, as)) {args : List (String × Tree)}
    {dests : List Place} {resume : Option SourcePt} :
    RowFinishes (Called prm src s) (callRow (fun q _ => q) prm src act scope fuel g args dests resume) :=
  callRow_ends_at fun _ _ _ _ entry _ => .inr ⟨e, g, as, at_, h, by rw [entryOf, entry]⟩

theorem called_started (at_ : RowStart s e) (h : spawnOf prm src e = some (g, as)) {q r : SourcePt}
    {ps : List Passed} (entry : entryWith g = (q, ps)) {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} : Called prm src s (.start q args dest r walk) :=
  .inr ⟨e, g, as, at_, h, by rw [entryOf, entry]⟩

/-- The expression an in-place update's statement assigns calls the update's
function. -/
theorem updateOf_call {u : UpdateCall} (h : updateOf prm src s = some u) :
    ∃ e a, s.kids.find? (·.prod == "expr") = some e ∧ callOf prm src e = some (u.fn, (u.param, a) :: u.rest) ∧
      updatedPlace? a = some (u.place, u.moves) := by
  unfold updateOf at h
  split at h
  · rename_i found
    obtain ⟨e, expr, call⟩ := Option.bind_eq_some_iff.1 found
    split at h
    · obtain ⟨⟨_, _⟩, place, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact ⟨e, _, expr, call, place⟩
    · cases h
  · cases h

theorem called_updateRow {u : UpdateCall} (kind : s.prod = "set_stmt") (h : updateOf prm src s = some u)
    {resume : Option SourcePt} :
    RowFinishes (Called prm src s) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  obtain ⟨e, a, expr, call, _⟩ := updateOf_call h
  cases entry : entryWith u.fn with
  | mk q ps =>
    unfold updateRow takeUpdated
    apply RowFinishes.of_withPlace
    intro p
    cases resume with
    | none =>
      dsimp only
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
    | some r =>
      have ends : ∀ args dests, RowFinishes (Called prm src s) (.finish (.call q args dests r)) := fun _ _ =>
        .finish _ (.inr ⟨e, _, _, .assigned kind expr, call, by rw [entryOf, entry]⟩)
      simp only [entry]
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _

theorem called_enterTarget {t : CallTarget} (supplies : Supplies src t) {hs : List Held} {dest : Place}
    {resume : Option SourcePt} : RowFinishes (Called prm src s) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    cases kind : t.kind with
    | supplied entry => exact .finish _ (.inl (supplies entry kind).2.2)
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ True.intro
        | split

theorem called_targetRow {t : CallTarget} (supplies : Supplies src t) {ts : List Tree} {dest : Place}
    {resume : Option SourcePt} :
    RowFinishes (Called prm src s) (targetRow (fun q _ => q) prm src act scope fuel t ts dest resume) :=
  RowFinishes.of_withAtoms fun _ => called_enterTarget supplies

theorem called_targetUpdateRow {u : TargetUpdate} (supplies : Supplies src u.target) {resume : Option SourcePt} :
    RowFinishes (Called prm src s) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => RowFinishes.of_withAtoms fun _ => called_enterTarget supplies
  · exact .read _ _ fun _ => RowFinishes.of_withAtoms fun _ => called_enterTarget supplies

theorem called_startTargetRow {t : CallTarget} (supplies : Supplies src t) {ts : List Tree} {dest : Option Place}
    {resume : Option SourcePt} :
    RowFinishes (Called prm src s) (startTargetRow (fun q _ => q) prm src act scope fuel t ts dest resume) := by
  unfold startTargetRow
  refine RowFinishes.of_withAtoms fun hs => RowFinishes.of_withPassed fun args => ?_
  split
  · exact .outside _
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _
      | some r => exact .finish _ (.inl (supplies entry kind).2.2)
    | host fn writes ends => cases resume <;> exact .outside _

theorem finishes_apply {Q : Control SourcePt → Prop} {op : ObjectOp} {h : Held} {dest : Place} {n : SourcePt}
    (go : Q (.goto n)) (create : ∀ kind walk v, Q (.create kind walk v dest n)) (share : ∀ o, Q (.share o dest n)) :
    RowFinishes Q (op.apply h dest n) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _
    | exact .finish _ go
    | exact .finish _ (create _ _ _)
    | exact .finish _ (share _)
    | (apply RowFinishes.read; intro)
    | split

end Parts

section Rows

variable {prm : RowParams} {src : Source} {info : PosLookup} {pt : SourcePt} {act : ActId} {f : SourceFn}
  {pi : PosInfo}

set_option maxHeartbeats 8000000 in
/-- A row of a statement enters a function of the source only by the call or
the start of one of its expressions. -/
theorem stmtRow_called (texts : ReaderTexts prm src) :
    RowFinishes (Called prm src pi.stmt) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes (Called prm src pi.stmt)
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  simp only [stmtRow]
  refine RowFinishes.of_ite (fun _ => jump) (fun _ => ?_)
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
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
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact called_callRow (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption)
         | exact called_callRow (.value (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.bound (by assumption) (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact called_callRow (.tested (.inl (by assumption)) (by assumption)) (by assumption)
         | exact called_callRow (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption)
         | exact called_callRow (.tested (.inr (.inr (by assumption))) (by assumption)) (by assumption)
         | exact called_callRow (.assigned (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.given (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.alone (by assumption) (by assumption)) (by assumption)
         | exact called_callRow (.returned (by assumption) (by assumption)) (by assumption))
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact called_targetRow (instance_supplies texts (by assumption))
         | exact called_targetRow (bound_supplies texts (by assumption)))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact called_targetUpdateRow (update_supplies texts (by assumption)))
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact called_startTargetRow (instance_supplies texts (by assumption)))
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => True.intro)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact called_updateRow (by assumption) (by assumption))
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply True.intro (fun _ _ _ => True.intro) fun _ => True.intro)
    | (with_reducible refine .finish _ ?_
       first
         | exact True.intro
         | exact called_started (.bound (by assumption) (by assumption) (by assumption) (by assumption)) (by assumption)
             (by first | assumption | rfl)
         | exact called_started (.alone (by assumption) (by assumption)) (by assumption)
             (by first | assumption | rfl))
    | dsimp only
    | split

/-! ## The phases after the first row -/

/-- The phases at which a statement of the production `k` goes on after its
first row. -/
def laterAt (k : String) (ph : Nat) : Bool :=
  ph == 1 || (4 ≤ ph && ph ≤ 9) || ph == 12 || ph == 14 || 20 ≤ ph ||
    (ph == 13 && ["return_stmt", "let_stmt", "give_stmt", "break_stmt", "continue_stmt"].contains k) ||
    (ph == 3 && ["expr_stmt", "for_stmt"].contains k) || (ph == 2 && k == "for_stmt") ||
    (ph == 15 && k == "expr_stmt") || (ph == 17 && k == "return_stmt")

theorem later_zero {k : String} {ph : Nat} (later : laterAt k ph = true) (h : (ph == 0) = true) : False := by
  obtain rfl := eq_of_beq h
  simp [laterAt] at later

theorem later_listed {k : String} {ph : Nat} (later : laterAt k ph = true) (h : (ph == 0 || ph == 16) = true) :
    False := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact later_zero later h
  · obtain rfl := eq_of_beq h
    simp [laterAt] at later

set_option maxHeartbeats 8000000 in
/-- A statement calls and starts nothing at a phase after its first row. -/
theorem stmtRow_quiet (later : laterAt pi.stmt.prod pt.phase = true) :
    RowFinishes BeginsNone (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes BeginsNone
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  simp only [stmtRow]
  refine RowFinishes.of_ite (fun _ => jump) (fun low => ?_)
  repeat' first
    | with_reducible exact .outside _
    | with_reducible exact jump
    | exact (later_zero later (by assumption)).elim
    | exact (later_listed later (by assumption)).elim
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply True.intro (fun _ _ _ => True.intro) fun _ => True.intro)
    | (with_reducible refine .finish _ ?_
       exact True.intro)
    | (first
         | with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
         | with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
         | with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
         | with_reducible show RowFinishes _ (withArgs _ _ _ _ _ _ _)
       exfalso
       clear jump
       have after : ¬ 20 ≤ pt.phase := low
       grind [laterAt])
    | dsimp only
    | split

/-- The row that ends a part's owner begins no activation. -/
theorem holdRow_quiet {m : PartMove} {second : Nat} :
    RowFinishes BeginsNone (holdRow (fun q _ => q) prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ True.intro
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

/-! ## The rows of a result list -/

/-- The expression of a result list whose value the row of its stage makes:
none where the stage ends a part's owner first. -/
def listedExpr (scope : List (String × String)) (es : List Tree) (i : Nat) (second : Bool) : Option Tree :=
  es[i]?.bind fun e =>
    match partMove? scope (.node "return_stmt" [e]) with
    | none => some e
    | some m => if second then some ((rowExprs m.stmt).headD e) else none

/-- The row of a result list's stage enters a function of the source only by
the call its expression is, and starts nothing. -/
def ListCalled (prm : RowParams) (src : Source) (scope : List (String × String)) (es : List Tree) (i : Nat)
    (second : Bool) : Control SourcePt → Prop
  | .call entry _ _ _ => src.fn? entry.fn = none ∨
      ∃ e g as, listedExpr scope es i second = some e ∧ callOf prm src e = some (g, as) ∧ entry = entryOf g
  | .start .. => False
  | _ => True

theorem listRow_called (texts : ReaderTexts prm src) {es : List Tree} {i : Nat} {second : Bool} :
    RowFinishes (ListCalled prm src pi.scope es i second) (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · rename_i e there
    have value : ∀ (scope : List (String × String)) (e' : Tree) (next : SourcePt),
        listedExpr pi.scope es i second = some e' → RowFinishes (ListCalled prm src pi.scope es i second)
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
        exact callRow_ends_at fun _ _ _ _ entry _ => .inr ⟨e', g, as, listed, call, by rw [entryOf, entry]⟩
      · split
        · rename_i t as found
          refine RowFinishes.of_withAtoms fun hs => ?_
          unfold enterTarget
          refine RowFinishes.of_withPassed fun args => ?_
          cases kind : t.kind with
          | supplied entry => exact .finish _ (.inl (instance_supplies texts found entry kind).2.2)
          | host fn writes ends =>
            dsimp only
            repeat' first
              | exact .outside _
              | exact .finish _ True.intro
              | split
        · split
          · exact RowFinishes.of_withAtom fun h =>
              finishes_apply True.intro (fun _ _ _ => True.intro) fun _ => True.intro
          · exact .outside _
          · exact RowFinishes.of_withExpr fun h => .write _ _ _ (.finish _ True.intro)
    dsimp only
    split
    · rename_i whole
      exact value pi.scope e _ (by simp only [listedExpr, there, Option.bind_some, whole])
    · rename_i m whole
      split
      · rename_i second_
        exact value _ _ _ (by simp only [listedExpr, there, Option.bind_some, whole, second_, ↓reduceIte])
      · exact holdRow_quiet.mono fun c h => by
          cases c <;> first | exact True.intro | exact h.elim

end Rows

end DescribeProof

end Kernel
