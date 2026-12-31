module

public import Whitefoot.DescribeProof.OwedMoves
public import Whitefoot.OwnProofs.OccupiedReleases

/-!
# A calling row writes nothing before its call (part L8, #2162)

A row that ends in a call evaluates the call's arguments, and evaluating an
argument reads and consumes and writes nothing (`Calm`). So a root the row empties
is empty in the store the callee starts in (`calm_gone`), and so is each whole
binding the listed acts of the call move (`owed_gone`).
-/

@[expose] public section


namespace Kernel.DescribeProof.MovedRows

open _root_.Kernel.DescribeProof.Formed

/-- After a write or a claim the row makes no call. -/
inductive Calm : Row SourcePt → Prop
  | read (p : Place) (k : Held → Row SourcePt) : (∀ h, Calm (k h)) → Calm (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row SourcePt) : (∀ h, Calm (k h)) → Calm (.consume p k mark)
  | write (p : Place) (v : Held) (next : Row SourcePt) : RowFinishes NoCall next → Calm (.write p v next)
  | claim (p : Place) (update : Held → Option Held) (k : Held → Row SourcePt) :
      (∀ h, RowFinishes NoCall (k h)) → Calm (.claim p update k)
  | outside (why : String) : Calm (.outside why)
  | finish (c : Control SourcePt) : Calm (.finish c)

namespace Calm

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

theorem of_quiet {row : Row SourcePt} (h : RowFinishes NoCall row) : Calm row := by
  induction h with
  | read p k _ ih => exact .read p k ih
  | consume p k _ ih => exact .consume p k ih
  | write p v next quiet _ => exact .write p v next quiet
  | claim p u k quiet _ => exact .claim p u k quiet
  | outside why => exact .outside why
  | finish c _ => exact .finish c

theorem related : OperandRelation (fun r (_ : Row SourcePt) => Calm r) where
  outside := fun why => .outside why
  read := by
    intro p k l h
    exact .read p k h
  consume := by
    intro p k l mark h
    exact .consume p k h

theorem of_ite {c : Prop} [Decidable c] {a b : Row SourcePt} (ha : c → Calm a) (hb : ¬ c → Calm b) :
    Calm (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem of_withAtom {n : Tree} {k : Held → Row SourcePt} (hk : ∀ h, Calm (k h)) :
    Calm (withAtom prm src act scope fuel n k) :=
  (related.operands prm src act scope fuel).1 n k k hk

theorem of_withPlace {n : Tree} {k : KeyedPlace → Row SourcePt} (hk : ∀ q, Calm (k q)) :
    Calm (withPlace prm src act scope fuel n k) :=
  (related.operands prm src act scope fuel).2.1 n k k hk

theorem of_withAtoms {ns : List Tree} {k : List Held → Row SourcePt} (hk : ∀ hs, Calm (k hs)) :
    Calm (withAtoms prm src act scope fuel ns k) :=
  related.atoms prm src act scope fuel ns k k hk

theorem of_withArgs {args : List (String × Tree)} {k : List (String × Held) → Row SourcePt}
    (hk : ∀ hs, Calm (k hs)) : Calm (withArgs prm src act scope fuel args k) :=
  related.args prm src act scope fuel args k k hk

theorem of_withHandles {ps : List Tree} {k : List ObjId → Row SourcePt} (hk : ∀ os, Calm (k os)) :
    Calm (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk []
  | cons p ps ih =>
    rw [withHandles]
    refine of_withPlace fun q => .read _ _ fun h => ?_
    split
    · exact ih fun os => hk (_ :: os)
    · exact .outside _

theorem of_takeOne {p : Place} {copy : Option Bool} {k : Held → Row SourcePt} (hk : ∀ h, Calm (k h)) :
    Calm (takeOne p copy k) := by
  cases copy with
  | none => exact .outside _
  | some copy =>
    cases copy with
    | false => exact .consume _ _ hk
    | true => exact .read _ _ hk

theorem of_takeHeld {ps : List (Place × Option Bool)} {k : List Held → Row SourcePt} (hk : ∀ hs, Calm (k hs)) :
    Calm (takeHeld ps k) := by
  induction ps generalizing k with
  | nil => exact hk []
  | cons e ps ih => exact of_takeOne fun _ => ih fun _ => hk _

theorem of_enterTarget {t : CallTarget} {hs : List Held} {dest : Place} {resume : Option SourcePt} :
    Calm (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget withPassed
  repeat' first
    | exact .outside _
    | exact .finish _
    | dsimp only
    | split

theorem of_callRow {g : SourceFn} {as : List (String × Tree)} {dests : List Place} {resume : Option SourcePt} :
    Calm (callRow (fun q _ => q) prm src act scope fuel g as dests resume) := by
  unfold callRow
  refine of_withArgs fun _ => ?_
  repeat' first
    | exact .outside _
    | exact .finish _
    | dsimp only
    | split

theorem of_targetRow {t : CallTarget} {ts : List Tree} {dest : Place} {resume : Option SourcePt} :
    Calm (targetRow (fun q _ => q) prm src act scope fuel t ts dest resume) := by
  unfold targetRow
  exact of_withAtoms fun _ => of_enterTarget

theorem of_takeUpdated {place : Tree} {moves : Bool} {enter : Place → Held → Row SourcePt}
    (h : ∀ q v, Calm (enter q v)) : Calm (takeUpdated prm src act scope fuel place moves enter) := by
  unfold takeUpdated
  refine of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => h _ _
  · exact .read _ _ fun _ => h _ _

theorem of_updateRow {u : UpdateCall} {resume : Option SourcePt} :
    Calm (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold updateRow
  refine of_takeUpdated fun _ _ => of_withArgs fun _ => ?_
  repeat' first
    | exact .outside _
    | exact .finish _
    | dsimp only
    | split

theorem of_targetUpdateRow {u : TargetUpdate} {resume : Option SourcePt} :
    Calm (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  unfold targetUpdateRow
  exact of_takeUpdated fun _ _ => of_withAtoms fun _ => of_enterTarget

end Calm

section Statement

variable {prm : RowParams} {src : Source} {act : ActId} {info : PosLookup} {pt : SourcePt} {f : SourceFn} {pi : PosInfo}

set_option maxHeartbeats 8000000 in
/-- The row of a statement makes no call after a write. -/
theorem stmtRow_calm : Calm (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes NoCall
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  simp only [stmtRow, routeReturn]
  refine Calm.of_ite (fun _ => .of_quiet jump) (fun _ => ?_)
  repeat' first
    | with_reducible exact Calm.outside _
    | with_reducible exact Calm.finish _
    | with_reducible exact RowFinishes.outside _
    | with_reducible exact jump
    | with_reducible exact Calm.of_quiet jump
    | with_reducible apply Calm.write
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply Calm.consume; intro)
    | (with_reducible apply Calm.read; intro)
    | (with_reducible apply Calm.of_withArgs; intro)
    | (with_reducible apply Calm.of_withPlace; intro)
    | (with_reducible apply Calm.of_withHandles; intro)
    | (with_reducible apply Calm.of_withAtom; intro)
    | (with_reducible apply Calm.of_takeHeld; intro)
    | (with_reducible apply Calm.of_takeOne; intro)
    | with_reducible exact Calm.of_callRow
    | with_reducible exact Calm.of_targetRow
    | with_reducible exact Calm.of_updateRow
    | with_reducible exact Calm.of_targetUpdateRow
    | with_reducible exact Calm.of_quiet startTarget_quiet
    | with_reducible exact Calm.of_quiet tail_quiet
    | (with_reducible show Calm (ObjectOp.apply _ _ _ _)
       exact .of_quiet (finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro))
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro)
    | (with_reducible show Calm (withExpr _ _ _ _ _ _ _)
       apply Calm.of_quiet)
    | (with_reducible show Calm (withExprs _ _ _ _ _ _ _)
       apply Calm.of_quiet)
    | (with_reducible show Calm (writeAll _ _)
       apply Calm.of_quiet)
    | (with_reducible show Calm (propagateCont _ _ _ _)
       apply Calm.of_quiet)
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
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible refine RowFinishes.finish _ ?_
       exact True.intro)
    | dsimp only
    | split

theorem listRow_calm {es : List Tree} {i : Nat} {second : Bool} :
    Calm (listRow (fun q _ => q) prm src pt act pi es i second) := by
  unfold listRow
  split
  · exact .outside _
  · have value : ∀ (e' : Tree) (next : SourcePt) (scope : List (String × String)), Calm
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
      intro e' next scope
      split
      · exact Calm.of_callRow
      · split
        · exact Calm.of_targetRow
        · split
          · exact Calm.of_withAtom fun h =>
              .of_quiet (finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro)
          · exact .outside _
          · exact .of_quiet (RowFinishes.of_withExpr fun h => .write _ _ _ (.finish _ True.intro))
    dsimp only
    split
    · exact value _ _ _
    · split
      · exact value _ _ _
      · exact .of_quiet ((holdRow_quiet (ph := 0)).mono fun c h => by
          cases c <;> first | exact True.intro | exact h.elim)

/-- So does the row at any point of the source. -/
theorem sourceRow_calm {p : SourcePt} (plain : p.caller = none) :
    Calm (sourceRowOf prm src info p act) := by
  unfold sourceRowOf sourceRowWith
  simp only [plain]
  repeat' first
    | exact .outside _
    | exact listRow_calm
    | exact stmtRow_calm
    | exact .of_quiet ((holdRow_quiet (ph := 0)).mono fun c h => by
        cases c <;> first | exact True.intro | exact h.elim)
    | refine Calm.of_ite (fun _ => ?_) fun _ => ?_
    | dsimp only
    | split

end Statement

/-! ## Runs of such rows -/

/-- Emptying any place keeps an empty root empty. -/
theorem put_none_gone {s t : Store} {p : Place} {ρ : Root} (h : s.put p none = some t) (gone : s.root? ρ = none) :
    t.root? ρ = none := by
  obtain ⟨w, rfl, whole, part⟩ := Occupancy.put_root h
  by_cases same : ρ = p.root
  · subst same
    rw [Store.root?_setRoot_self]
    by_cases path : p.path = []
    · exact whole path
    · have reached := h
      unfold Store.put at reached
      split at reached
      · exact absurd ‹_› path
      · simp only [gone] at reached
        cases reached
  · rw [Store.root?_setRoot_other _ _ same]
    exact gone

/-- A root empty before a calm row's call is empty at it. -/
theorem calm_gone (r : StrandReach) {row : Row SourcePt} (h : Calm row) {ρ : Root} :
    ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent} {entry resume : SourcePt}
      {args : List (String × Held)} {dests : List Place},
      execRow r row s acc = .ok s' evs (.call entry args dests resume) → s.root? ρ = none → s'.root? ρ = none := by
  induction h with
  | read p k _ ih =>
    intro s acc s' evs entry resume args dests h gone
    simp only [execRow] at h
    split at h <;> first
      | exact ih _ h gone
      | cases h
  | consume p k _ ih =>
    intro s acc s' evs entry resume args dests h gone
    simp only [execRow] at h
    split at h
    · rename_i put
      exact ih _ h (put_none_gone put gone)
    · cases h
  | write p v next quiet =>
    intro s acc s' evs entry resume args dests h gone
    simp only [execRow] at h
    split at h
    · exact (own_execRow_finishes r quiet h).elim
    · cases h
  | claim p u k quiet =>
    intro s acc s' evs entry resume args dests h gone
    simp only [execRow] at h
    split at h <;> (try split at h) <;> (try split at h) <;> first
      | exact (own_execRow_finishes r (quiet _) h).elim
      | cases h
  | outside why =>
    intro s acc s' evs entry resume args dests h
    simp [execRow] at h
  | finish c =>
    intro s acc s' evs entry resume args dests h gone
    simp only [execRow, RowResult.ok.injEq] at h
    rw [← h.1]
    exact gone

/-- A calm row that consumes a whole root before its call leaves the root empty. -/
theorem taken_gone (r : StrandReach) {pl : Place} {row : Row SourcePt} (h : Taken pl row) (calm : Calm row) {ρ : Root}
    (whole : pl.redirectBy r.redirect = ⟨ρ, []⟩) :
    ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent} {entry resume : SourcePt}
      {args : List (String × Held)} {dests : List Place},
      execRow r row s acc = .ok s' evs (.call entry args dests resume) → s'.root? ρ = none := by
  induction h with
  | here k mark =>
    intro s acc s' evs entry resume args dests h
    cases calm with
    | consume _ _ later =>
      simp only [execRow] at h
      split at h
      · rename_i put
        refine calm_gone r (later _) h ?_
        rw [whole] at put
        obtain ⟨w, rfl, all, _⟩ := Occupancy.put_root put
        rw [Store.root?_setRoot_self]
        exact all rfl
      · cases h
  | read p k _ ih =>
    intro s acc s' evs entry resume args dests h
    cases calm with
    | read _ _ later =>
      simp only [execRow] at h
      split at h <;> first
        | exact ih _ (later _) h
        | cases h
  | consume p k _ ih =>
    intro s acc s' evs entry resume args dests h
    cases calm with
    | consume _ _ later =>
      simp only [execRow] at h
      split at h <;> first
        | exact ih _ (later _) h
        | cases h
  | write p v next _ _ =>
    intro s acc s' evs entry resume args dests h
    cases calm with
    | write _ _ _ quiet =>
      simp only [execRow] at h
      split at h
      · exact (own_execRow_finishes r quiet h).elim
      · cases h
  | claim p u k _ _ =>
    intro s acc s' evs entry resume args dests h
    cases calm with
    | claim _ _ _ quiet =>
      simp only [execRow] at h
      split at h <;> (try split at h) <;> (try split at h) <;> first
        | exact (own_execRow_finishes r (quiet _) h).elim
        | cases h
  | outside why =>
    intro s acc s' evs entry resume args dests h
    simp [execRow] at h
  | finish c hq =>
    intro s acc s' evs entry resume args dests h
    simp only [execRow, RowResult.ok.injEq] at h
    rw [h.2.2] at hq
    exact hq.elim

end Kernel.DescribeProof.MovedRows

namespace Kernel.DescribeProof.OwedMoves

open MovedRows

/-- A binding the listed acts of a call move is empty in the store the row leaves
at the call. -/
theorem owed_gone {R : Reader} {src : SourceProgram} {p : SourcePt} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {root : String} (reads : R.Reads src) (caller : p.caller = none)
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls) (moved : MovedAmong root before) {act : ActId}
    {reach : StrandReach} (plain : reach.redirect = []) {store store' : Store} {events : List RowEvent}
    {entry resume : SourcePt} {args : List (String × Held)} {dests : List Place}
    (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] =
      .ok store' events (.call entry args dests resume)) :
    store'.root? (.binding act root) = none :=
  taken_gone reach (owed_moves reads caller listed moved act) (sourceRow_calm caller) (by rw [plain]; rfl) ran

end Kernel.DescribeProof.OwedMoves
