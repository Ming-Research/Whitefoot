module

public import Whitefoot.RowReasons.Operands
public import Whitefoot.SourceSites

/-!
# The reasons and the points the construct table's rows give

`sourceRowWith_ends`: the row of a statement of the source gives only reasons
of `RowFine` and goes on at points of the source.
-/

@[expose] public section


namespace Kernel

private theorem fine_function (x : String) : RowFine s!"no function {x}" := by
  have eq : s!"no function {x}" = "no function " ++ x ++ "" := by
    show "no function " ++ x = "no function " ++ x ++ ""
    simp
  rw [eq]
  exact .of_other (other_of_around (b := "no function ") (a := "") (by decide +kernel) (by decide +kernel)
    (matches_around _ x _))

variable {P : Type}

namespace RowReasons

/-! ## The construct table's rows

`mk` makes a code's points of the source's. Every point a construct row goes
on at has no saved caller. -/

private theorem entry_caller {g : SourceFn} {e : SourcePt} {ps : List Passed} (h : entryWith g = (e, ps)) :
    e.caller = none := by
  have none := entryWith_caller g
  rw [h] at none
  exact none

section Rows

variable {G : P → Prop} {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source}
  {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem selectArm_fine {arms : List Tree} {v : Owned} {why : String}
    (h : selectArm prm src arms v = .error why) : RowFine why := by
  unfold selectArm at h
  dsimp only at h
  split at h
  · rename_i r hit
    subst h
    obtain ⟨⟨i, a⟩, _, given⟩ := List.exists_of_findSome?_eq_some hit
    dsimp only at given
    repeat' split at given
    all_goals first
      | (cases given; done)
      | (cases given; decide +kernel)
  · split at h
    · cases h
    · cases h
      decide +kernel

private theorem atomicChoice_fine {pt : SourcePt} {n : Nat} {why : String}
    (h : atomicChoice prm src pt n = .error why) (apart : why ≠ whyTwoObjects) : RowFine why := by
  unfold atomicChoice at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)
    | (cases h; exact absurd rfl apart)

private theorem resume_map {A : Type} {g : A → P} {o : Option A} {r : P} (h : o.map g = some r)
    (hg : ∀ a, G (g a)) : G r := by
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact hg a

private theorem resume_some {q r : P} (h : some q = some r) (hq : G q) : G r := by
  cases h
  exact hq

theorem ends_callRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {g : SourceFn}
    {as : List (String × Tree)} {dests : List Place} {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (callRow mk prm src act scope fuel g as dests resume) := by
  have plain := entryWith_caller g
  cases entry : entryWith g with
  | mk e ps =>
    rw [entry] at plain
    unfold callRow
    apply ends_withArgs
    intro args
    cases resume with
    | none => exact .outside _ (by decide +kernel)
    | some r =>
      simp only [entry]
      exact .finish _ ⟨good _ _ plain, hr r rfl⟩

private theorem ends_updateRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {u : UpdateCall}
    {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (updateRow mk prm src act scope fuel u resume) := by
  unfold updateRow
  refine ends_takeUpdated fun q v => ends_withArgs fun args => ?_
  cases resume with
  | none => exact .outside _ (by decide +kernel)
  | some r => exact .finish _ ⟨good _ _ (entryWith_caller _), hr r rfl⟩

/-- A supplied definition's entry is no member's. -/
abbrev PlainEntry (t : CallTarget) : Prop := ∀ entry, t.kind = .supplied entry → entry.caller = none

private theorem instance_plain (texts : ReaderTexts prm src) {caller : String} {marked : Option String} {e : Tree}
    {t : CallTarget} {as : List Tree} (h : instanceOf? prm src caller marked e = some (t, as)) : PlainEntry t := by
  obtain ⟨at_, given⟩ := instanceOf?_target h
  exact fun entry kind => (texts.supplied _ _ _ _ given kind).1

private theorem bound_plain (texts : ReaderTexts prm src) {caller : String} {marked : Option String}
    {o : Option Tree} {t : CallTarget} {as : List Tree}
    (h : (o.bind fun c => instanceOf? prm src caller marked (.node "expr" [c])) = some (t, as)) : PlainEntry t := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp h
  exact instance_plain texts found

private theorem update_plain (texts : ReaderTexts prm src) {caller : String} {s : Tree} {u : TargetUpdate}
    (h : targetUpdateOf? prm src caller s = some u) : PlainEntry u.target := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i found
    obtain ⟨e, _, found⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact instance_plain texts found
    · cases h
  · cases h

private theorem ends_enterTarget (good : ∀ q ps, q.caller = none → G (mk q ps)) {t : CallTarget}
    (plain : PlainEntry t) {hs : List Held} {dest : Place} {resume : Option P}
    (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (enterTarget mk t hs dest resume) := by
  unfold enterTarget
  refine ends_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _ (by decide +kernel)
  | some r =>
    have back := hr r rfl
    cases kind : t.kind with
    | supplied entry => exact .finish _ ⟨good _ _ (plain entry kind), back⟩
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _ (by decide +kernel)
        | exact .finish _ back
        | exact .finish _ True.intro
        | split

private theorem ends_targetRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {t : CallTarget}
    (plain : PlainEntry t) {as : List Tree} {dest : Place} {resume : Option P}
    (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (targetRow mk prm src act scope fuel t as dest resume) :=
  ends_withAtoms fun _ => ends_enterTarget good plain hr

private theorem ends_targetUpdateRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {u : TargetUpdate}
    (plain : PlainEntry u.target) {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (targetUpdateRow mk prm src act scope fuel u resume) := by
  unfold targetUpdateRow
  exact ends_takeUpdated fun _ _ => ends_withAtoms fun _ => ends_enterTarget good plain hr

private theorem ends_startTargetRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {t : CallTarget}
    (plain : PlainEntry t) (own : ∀ fn writes ends, t.kind ≠ .host fn writes ends) {as : List Tree}
    {dest : Option Place} {resume : Option P} (hr : ∀ r, resume = some r → G r) :
    RowEnds (Control.Settled G) RowFine (startTargetRow mk prm src act scope fuel t as dest resume) := by
  unfold startTargetRow
  refine ends_withAtoms fun hs => ends_withPassed fun args => ?_
  split
  · exact .outside _ (by decide +kernel)
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _ (by decide +kernel)
      | some r => exact .finish _ ⟨good _ _ (plain entry kind), hr r rfl⟩
    | host fn writes ends => exact absurd kind (own _ _ _)

private theorem ends_tailRow (good : ∀ q ps, q.caller = none → G (mk q ps)) {info : PosLookup} {pt : SourcePt}
    {f : SourceFn} {as : List Tree} :
    RowEnds (Control.Settled G) RowFine (tailRow mk prm src info pt act scope fuel f as) := by
  unfold tailRow
  exact ends_withAtoms fun _ => ends_withPassed fun _ => .finish _ (good _ _ (entryWith_caller _))

private theorem ends_apply {op : ObjectOp} {h : Held} {dest : Place} {next : P} (hn : G next) :
    RowEnds (Control.Settled G) RowFine (op.apply h dest next) := by
  unfold ObjectOp.apply
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact .finish _ hn
    | (apply RowEnds.read; intro)
    | split

theorem ends_edge (good : ∀ q ps, q.caller = none → G (mk q ps)) {info : PosLookup} {f : SourceFn}
    {pos : SPos} {ph : Nat} {established : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} {own : List String} :
    RowEnds (Control.Settled G) RowFine (edge mk prm info f act pos ph established target first own) := by
  unfold edge
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact .finish _ (good _ _ rfl)
    | dsimp only
    | split

set_option maxHeartbeats 8000000 in
private theorem stmtRow_ends (texts : ReaderTexts prm src) (good : ∀ q ps, q.caller = none → G (mk q ps))
    (info : PosLookup) {pt : SourcePt} (plain : pt.caller = none) (f : SourceFn) (pi : PosInfo)
    (stand : RowStands prm src f pt pi.stmt) :
    RowEnds (Control.Settled G) RowFine (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn, takeParts, withCovered]
  refine ends_ite ?_ ?_
  -- Each alternative first matches the row's head without unfolding, so that
  -- one that does not apply fails at once.
  repeat' first
    | (with_reducible refine .outside _ ?_
       first
         | decide +kernel
         | exact selectArm_fine (by assumption)
         | exact RowFine.of_other (texts.outcome _ _ (by assumption))
         | (split <;> decide +kernel)
         | exact atomicChoice_fine (by assumption) (stand.choice (by assumption) (by assumption)))
    | (with_reducible refine .finish _ ?_
       first
         | exact True.intro
         | exact good _ _ (by first | rfl | exact plain)
         | exact ⟨atomicHeader_settled texts, good _ _ rfl⟩
         | exact ⟨good _ _ (entry_caller (by assumption)), resume_map (by assumption) fun _ => good _ _ rfl⟩
         | exact ⟨good _ _ (entryWith_caller _), resume_map (by assumption) fun _ => good _ _ rfl⟩)
    | with_reducible exact ends_edge good
    | with_reducible exact ends_tailRow good
    | (with_reducible refine ends_targetRow good ?_ ?_
       · first
           | exact instance_plain texts (by assumption)
           | exact bound_plain texts (by assumption)
       · first
           | exact fun _ eq => resume_some eq (good _ _ (by first | rfl | exact plain))
           | exact fun _ eq => resume_map eq fun _ => good _ _ (by first | rfl | exact plain))
    | (with_reducible refine ends_startTargetRow good ?_ ?_ ?_
       · exact instance_plain texts (by assumption)
       · first
           | exact stand.host (.inl ⟨by assumption, _, by assumption, by assumption⟩) (by assumption)
           | exact stand.host (.inr ⟨by assumption, _, _, by assumption, rfl⟩) (by assumption)
       · exact fun _ eq => resume_map eq fun _ => good _ _ (by first | rfl | exact plain))
    | (with_reducible refine ends_targetUpdateRow good ?_ ?_
       · exact update_plain texts (by assumption)
       · exact fun _ eq => resume_map eq fun _ => good _ _ rfl)
    | (with_reducible refine ends_callRow good ?_
       first
         | exact fun _ eq => resume_some eq (good _ _ (by first | rfl | exact plain))
         | exact fun _ eq => resume_map eq fun _ => good _ _ (by first | rfl | exact plain))
    | (with_reducible refine ends_updateRow good ?_
       exact fun _ eq => resume_map eq fun _ => good _ _ rfl)
    | (with_reducible refine ends_apply ?_
       first
         | exact good _ _ (by first | rfl | exact plain)
         | exact resume_map (by assumption) fun _ => good _ _ rfl
         | exact resume_some (by assumption) (good _ _ (by first | rfl | exact plain)))
    | (with_reducible refine ends_propagateCont (fun v why eq => .of_other (texts.outcome v why eq)) ?_ ?_ _ <;>
         intro)
    | with_reducible refine ends_writeAll ?_
    | with_reducible refine .write _ _ _ ?_
    | (with_reducible refine ends_takeHeld ?_; intro)
    | (with_reducible refine ends_takeOne ?_; intro)
    | (with_reducible refine .consume _ _ ?_; intro)
    | (with_reducible refine .read _ _ ?_; intro)
    | (with_reducible refine ends_withArgs ?_; intro)
    | (with_reducible refine ends_withHandles ?_; intro)
    | (with_reducible refine ends_withPlace ?_; intro)
    | (with_reducible refine ends_withAtom ?_; intro)
    | (with_reducible refine ends_withExpr texts ?_; intro)
    | (with_reducible refine ends_withExprs texts ?_; intro)
    | dsimp only
    | split
  -- A join point stands at its start, a join of whole statements in a function
  -- that starts one, and a self-tail call in no atomic block.
  all_goals
    exfalso
    first
      | exact stand.tail (by assumption) (by assumption) (by assumption) (by assumption)
      | (have starts := stand.whole (by assumption)
         contradiction)
      | (obtain ⟨start, block⟩ := stand.binds (by first | exact .inl (by assumption) | exact .inr (by assumption))
         obtain ⟨⟨x, ck⟩, start⟩ := Option.isSome_iff_exists.1 start
         obtain ⟨ss, block⟩ := Option.isSome_iff_exists.1 block
         simp_all <;> (rename_i no; exact no _ _ _ _ rfl rfl rfl rfl))

private theorem holdRow_ends (good : ∀ q ps, q.caller = none → G (mk q ps)) {pt : SourcePt}
    (plain : pt.caller = none) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowEnds (Control.Settled G) RowFine (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _ (by decide +kernel)
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ (good _ _ plain)
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact ends_withAtom fun v => .write _ v _ ih

private theorem listRow_ends (texts : ReaderTexts prm src) (good : ∀ q ps, q.caller = none → G (mk q ps))
    {pt : SourcePt} (plain : pt.caller = none) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    RowEnds (Control.Settled G) RowFine (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact holdRow_ends good plain pi _ _
    | (with_reducible refine ends_targetRow good ?_ ?_
       · exact instance_plain texts (by assumption)
       · exact fun _ eq => resume_some eq (good _ _ plain))
    | exact ends_callRow good fun _ eq => resume_some eq (good _ _ plain)
    | exact ends_apply (good _ _ plain)
    | exact .write _ _ _ (.finish _ (good _ _ plain))
    | (apply ends_withAtom; intro)
    | (refine ends_withExpr texts ?_; intro)
    | dsimp only
    | split

/-- The row at a point of the source without a saved caller. -/
theorem sourceRowWith_ends (texts : ReaderTexts prm src) (good : ∀ q ps, q.caller = none → G (mk q ps))
    (info : PosLookup) {pt : SourcePt} (plain : pt.caller = none)
    (stands : ∀ {f pi s}, src.fn? pt.fn = some f → info f pt.pos = some pi →
      (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) → RowStands prm src f pt s)
    (act : ActId) :
    RowEnds (Control.Settled G) RowFine (sourceRowWith mk prm src info pt act) := by
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, plain, hf]
    refine .outside _ ?_
    split
    · decide +kernel
    · exact fine_function _
  | some f =>
    cases hi : info f pt.pos with
    | none =>
      simp only [sourceRowWith, plain, hf, hi]
      exact .outside _ (by decide +kernel)
    | some pi =>
      cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
      | some found =>
        obtain ⟨es, i, second⟩ := found
        simp only [sourceRowWith, plain, hf, hi, stage]
        exact listRow_ends texts good plain pi es i second
      | none =>
      cases moves : partMove? pi.scope pi.stmt with
      | none =>
        simp only [sourceRowWith, plain, hf, hi, stage, moves]
        exact stmtRow_ends texts good info plain f pi (stands hf hi (.inl rfl))
      | some m =>
        by_cases start : pt.phase = 0
        · simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_left start]
          exact holdRow_ends good plain pi m _
        · have here := stands hf hi (.inr ⟨m, moves, rfl⟩)
          have stand : RowStands prm src f { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase }
              m.stmt := by
            by_cases second : pt.phase = afterPartMove
            · rw [ite_eq_left second]
              refine ⟨fun h => ?_, fun h => ?_, here.host, here.tail, here.objects⟩
              · have h : (0 : Nat) = 5 ∨ (0 : Nat) = 6 := h
                omega
              · have h : (0 : Nat) = 14 := h
                omega
            · rw [ite_eq_right second]
              exact here
          have row := stmtRow_ends (act := act) texts good info
            (pt := { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase }) plain f
            { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope } stand
          simp only [sourceRowWith, plain, hf, hi, stage, moves, ite_eq_right start]
          simpa only [plain] using row

end Rows

end RowReasons

end Kernel
