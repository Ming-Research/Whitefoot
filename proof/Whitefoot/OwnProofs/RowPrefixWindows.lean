import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.StatesApart
import Whitefoot.OwnProofs.RowComparison
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.CallReplay

/-!
# Part L4, block D, part 5c4c4. Windows and covering selections

The exact path of an access is read in its own store. A take's address
and descriptor reads leave that store unchanged up to the consumption.
The length write follows it: its place resolved after the consumption is
the one resolved before, so it writes the length the take first read.
For a positive separation answer, the caller's comparison covers the
current selections, including the base of an empty range.
-/

namespace Kernel

variable {kw : KeyWidths}

section
variable {Ty : Type} [DecidableEq Ty]

theorem cut_enclosed {tc : TypeCells Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {l : Loc Ty} {x outer : Sel} {r : RPlace Ty}
    (resolved : l.known.hasDeref = false)
    (holds : locHolds tc val (formationStore entry now act l.known.root) act l x.places x.base? = true)
    (root : r.root = l.known.root) (pathPrefix : r.steps <+: l.known.steps)
    (selected : concretize tc val (formationStore entry now act r.root) act r = some outer) :
    (∀ q ∈ x.places, outer.holds q = true) ∧
      (∀ b ∈ x.base?, outer.base? = some b ∨ outer.holds b = true) := by
  obtain ⟨rest, steps⟩ := pathPrefix
  have withoutDeref : ∀ step ∈ rest, step ≠ .deref := by
    intro step mem eq
    subst step
    have bad : (StepR.deref : StepR Ty) ∈ l.known.steps := by
      rw [← steps]
      exact List.mem_append_right _ mem
    simp [RPlace.hasDeref, bad] at resolved
  let st := formationStore entry now act l.known.root
  have enclosed := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  have pathEq : l.known = ⟨r.root, r.steps ++ rest⟩ := by
    cases h : l.known with
    | mk base selectors =>
      rw [h] at root steps
      simp only at root steps
      rw [root, steps]
  have unfoldPath : concretize tc val st act l.known =
      rest.foldl (ovStep tc val st) (concretize tc val st act r) := by
    rw [pathEq, ov_conc_append]
  rw [unfoldPath] at enclosed
  have outerEncloses := Joins.enclose_prefix rest _ withoutDeref enclosed
  change concretize tc val (formationStore entry now act r.root) act r = some outer at selected
  rw [root] at selected
  change Joins.Encloses (concretize tc val st act r) x.places x.base? at outerEncloses
  rw [selected] at outerEncloses
  refine ⟨fun q hq => ?_, fun b hb => ?_⟩
  · exact ov_holds_iff.mpr (outerEncloses.1 q hq)
  · rcases outerEncloses.2 b hb with h | ⟨es, h⟩
    · exact .inr (ov_holds_iff.mpr h)
    · cases h
      exact .inl rfl

private theorem covered_prefix {c : Ctx Ty} {name : String} {w : Bool}
    {p : RPlace Ty} {e : RowEntry} (cover : entryCovers c.tc c.proves name w p e = true) :
    e.path.place = p.take (e.path.place (Ty := Ty)).steps.length ∧
      (e.path.place (Ty := Ty)).steps.length ≤ p.steps.length := by
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq] at cover
  exact ⟨ov_judge_same (beq_iff_eq.mp cover.2), cover.1.2⟩

private theorem param_selection {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {name : String} {p : RPlace Ty} {x outer : Sel} {e : RowEntry} {w : Bool}
    (root : p.root = .refParam name) (mem : e ∈ c.body.row)
    (cover : entryCovers c.tc c.proves name w p e = true)
    (cut : AtComparedCut c.tc val entry now act p x)
    (selected : concretize c.tc val entry act e.path.place = some outer) :
    CoveringSelection c val entry now act p x e.path.place w outer := by
  obtain ⟨path, len⟩ := covered_prefix cover
  obtain ⟨l, resolved, holds, choice⟩ := cut
  have nowSelected : concretize c.tc val (formationStore entry now act (e.path.place (Ty := Ty)).root)
      act e.path.place = some outer := by
    rw [row_path_selection_eq (st' := entry) e.path]
    · exact selected
    · simp only [RowPath.place, formationStore, Store.root?_setRoot_self]
  have rootEq := congrArg RPlace.root path
  have sameRoot : (e.path.place (Ty := Ty)).root = p.root := rootEq
  have pathPrefix : e.path.place.steps <+: l.known.steps := by
    rcases choice with ⟨_, first⟩ | ⟨t, eq⟩
    · have h : e.path.place.steps <+: p.steps := by
        let n := (e.path.place (Ty := Ty)).steps.length
        have eq : e.path.place.steps = p.steps.take n := congrArg RPlace.steps path
        refine ⟨p.steps.drop n, ?_⟩
        rw [eq]
        exact List.take_append_drop _ _
      obtain ⟨a, ha⟩ := h
      obtain ⟨b, hb⟩ := first
      exact ⟨a ++ b, by rw [← List.append_assoc, ha, hb]⟩
    · rw [eq] at len path
      have cut := congrArg RPlace.steps (rowPath_part path len).2
      rw [cut]
      exact List.take_prefix _ _
  have root' : p.root = l.known.root := by
    rcases choice with h | ⟨_, h⟩
    · exact h.1
    · rw [h]
      rfl
  refine ⟨?_, selected, nowSelected, cut_enclosed resolved holds (sameRoot.trans root') pathPrefix nowSelected⟩
  rw [root]
  exact ⟨e, mem, cover, rfl⟩

private theorem constant_selection {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {name : String} {p : RPlace Ty} {x outer : Sel} (root : p.root = .constant name)
    (cut : AtComparedCut c.tc val entry now act p x)
    (selected : concretize c.tc val entry act ⟨.constant name, []⟩ = some outer) :
    CoveringSelection c val entry now act p x ⟨.constant name, []⟩ false outer := by
  obtain ⟨l, resolved, holds, choice⟩ := cut
  have root' : (SRoot.constant name) = l.known.root := by
    rw [← root]
    rcases choice with h | ⟨_, h⟩
    · exact h.1
    · rw [h]
      rfl
  have nowSelected : concretize c.tc val (formationStore entry now act (.constant name)) act
      ⟨.constant name, []⟩ = some outer := selected
  refine ⟨?_, selected, nowSelected, cut_enclosed (r := ⟨.constant name, []⟩) resolved holds root'
    ⟨l.known.steps, rfl⟩ nowSelected⟩
  rw [root]
  exact ⟨rfl, rfl⟩

omit [DecidableEq Ty] in
private theorem compared_places {tc : TypeCells Ty} {val : Valuation} {entry : Store}
    {act : ActId} {r s : RPlace Ty} (h : coveringPathsApart tc val entry act r s = true) :
    ∃ u v, concretize tc val entry act r = some u ∧ concretize tc val entry act s = some v ∧
      (Query.apart r s).holds tc val entry act = true ∧
      clearOfLength tc val entry act r s = true ∧ clearOfLength tc val entry act s r = true := by
  simp only [coveringPathsApart, Bool.and_eq_true] at h
  cases hr : concretize tc val entry act r with
  | none => simp [hr] at h
  | some u =>
    cases hs : concretize tc val entry act s with
    | none => simp [hs] at h
    | some v => exact ⟨u, v, rfl, rfl, h.1.2, h.2⟩

/-- An entry's path that takes the length of selected elements a reference
parameter was passed, `es` among them. -/
def LengthEntry (entry : Store) (act : ActId) (r : RPlace Ty) (es : List Place) : Prop :=
  ∃ b full m ss, rootSel entry act r.root = some (.elems b full) ∧ r.steps = .measure m :: ss ∧
    ∀ z ∈ es, z ∈ full

omit [DecidableEq Ty] in
private theorem clear_length {tc : TypeCells Ty} {val : Valuation} {entry : Store} {act : ActId}
    {r s : RPlace Ty} {u : Sel} {es : List Place} (clear : clearOfLength tc val entry act r s = true)
    (hu : concretize tc val entry act r = some u) (len : LengthEntry entry act s es) :
    ∀ w ∈ u.reach, ∀ z ∈ es, machineRel.properPrefix w z = false := by
  obtain ⟨b, full, m, ss, root, steps, sub⟩ := len
  intro w hw z hz
  unfold clearOfLength at clear
  rw [root, steps, hu] at clear
  have one := List.all_eq_true.mp (List.all_eq_true.mp
    (show (u.reach.all fun w => full.all fun z => !machineRel.properPrefix w z) = true from clear) w hw) z (sub z hz)
  simpa using one

/-- A comparison can use a shorter right cut if every covering entry that
actually selects in the entry store already covers the cut, or takes the
length of the elements the cut selects. This lets a caller omit the suffix on
a captured range. -/
theorem groundedLength {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {p q : RPlace Ty} {x y : Sel} {extra : List (StepR Ty)} {L : Prop} (opened : StatesOpened c.body entry now act)
    (checked : apartGround c.tc c.proves c.body val entry act p (q.extend extra) = true)
    (short : ∀ name write e v, entryCovers c.tc c.proves name write (q.extend extra) e = true →
      concretize c.tc val entry act e.path.place = some v →
      entryCovers c.tc c.proves name write q e = true ∨ (L ∧ LengthEntry entry act (e.path.place (Ty := Ty)) y.places))
    (px : AtComparedCut c.tc val entry now act p x) (qy : AtComparedCut c.tc val entry now act q y) :
    p.root ≠ q.root ∧
      ((∃ r s a b u v, CoveringSelection c val entry now act p x r a u ∧
        CoveringSelection c val entry now act q y s b v ∧ (a = true ∨ b = true) ∧
        (Query.apart r s).holds c.tc val entry act = true) ∨
      (ParameterBesideState p.root q.root ∧ RootsBeside entry now act p.root q.root) ∨
      (L ∧ ∃ r a u, CoveringSelection c val entry now act p x r a u ∧
        ∀ w ∈ u.reach, ∀ z ∈ y.places, machineRel.properPrefix w z = false)) := by
  have root : (q.extend extra).root = q.root := rfl
  cases hp : p.root <;> cases hq : q.root <;>
    simp only [apartGround, root, hp, hq, Bool.and_eq_true, Bool.and_false] at checked
  all_goals try contradiction
  case refParam.state name binder =>
    refine ⟨by simp, .inr (.inl ⟨.inl ⟨name, binder, rfl, rfl⟩, ?_⟩)⟩
    exact StatesApart.rootsBeside opened checked.2.1 checked.2.2
  case state.refParam binder name =>
    refine ⟨by simp, .inr (.inl ⟨.inr ⟨name, binder, rfl, rfl⟩, ?_⟩)⟩
    exact (StatesApart.rootsBeside opened checked.2.1 checked.2.2).swap
  · obtain ⟨different, rows⟩ := checked.2
    obtain ⟨e, he, eOk⟩ := List.any_eq_true.mp rows
    obtain ⟨coverP, others⟩ := Bool.and_eq_true_iff.mp eOk
    obtain ⟨f, hf, fOk⟩ := List.any_eq_true.mp others
    obtain ⟨fCovers, apart⟩ := Bool.and_eq_true_iff.mp fOk
    obtain ⟨coverQ, writes⟩ := Bool.and_eq_true_iff.mp fCovers
    obtain ⟨u, v, hu, hv, apart, clear, _⟩ := compared_places apart
    have left := param_selection (w := e.cat == .writes) hp he
      (by cases hc : e.cat <;> simpa [entryCovers, hc] using coverP) px hu
    refine ⟨?_, ?_⟩
    · intro eq
      simp [SRoot.refParam.inj eq] at different
    · rcases short _ _ _ _ coverQ hv with cover | ⟨given, len⟩
      · exact .inl ⟨e.path.place, f.path.place, e.cat == .writes, f.cat == .writes, u, v, left,
          param_selection hq hf (by cases hc : f.cat <;> simpa [entryCovers, hc] using cover) qy hv,
          Bool.or_eq_true_iff.mp writes, apart⟩
      · exact .inr (.inr ⟨given, e.path.place, _, u, left, clear_length clear hu len⟩)
  · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp checked.2
    obtain ⟨cover, apart⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u, v, hu, hv, apart, _⟩ := compared_places apart
    exact ⟨by simp, .inl ⟨e.path.place, _, true, false, u, v,
      param_selection hp he cover px hu, constant_selection hq qy hv, .inl rfl, apart⟩⟩
  · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp checked.2
    obtain ⟨cover, apart⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u, v, hu, hv, apart, _, clear⟩ := compared_places apart
    have left := constant_selection hp px hv
    refine ⟨by simp, ?_⟩
    rcases short _ _ _ _ cover hu with cover | ⟨given, len⟩
    · exact .inl ⟨_, e.path.place, false, true, v, u, left, param_selection hq he cover qy hu, .inr rfl,
        RowComparison.query_of_apart hv hu (RowComparison.query_apart apart hu hv).swap⟩
    · exact .inr (.inr ⟨given, _, _, v, left, clear_length clear hv len⟩)

/-- The comparison where every covering entry covers the cut itself. -/
theorem groundedComparison {c : Ctx Ty} {val : Valuation} {entry now : Store} {act : ActId}
    {p q : RPlace Ty} {x y : Sel} {extra : List (StepR Ty)} (opened : StatesOpened c.body entry now act)
    (checked : apartGround c.tc c.proves c.body val entry act p (q.extend extra) = true)
    (short : ∀ name write e v, entryCovers c.tc c.proves name write (q.extend extra) e = true →
      concretize c.tc val entry act e.path.place = some v →
      entryCovers c.tc c.proves name write q e = true)
    (px : AtComparedCut c.tc val entry now act p x) (qy : AtComparedCut c.tc val entry now act q y) :
    p.root ≠ q.root ∧
      ((∃ r s a b u v, CoveringSelection c val entry now act p x r a u ∧
        CoveringSelection c val entry now act q y s b v ∧ (a = true ∨ b = true) ∧
        (Query.apart r s).holds c.tc val entry act = true) ∨
      (ParameterBesideState p.root q.root ∧ RootsBeside entry now act p.root q.root)) := by
  obtain ⟨ne, found⟩ := groundedLength (L := False) opened checked
    (fun _ _ _ _ h sel => .inl (short _ _ _ _ h sel)) px qy
  exact ⟨ne, found.imp_right fun h => h.resolve_right fun none => none.1⟩

end

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem RowAccess.traceAccess {d : RowRun C P Ty} (x : RowAccess d) :
    (RowEvent.accesses d.events)[(RowEvent.accesses x.prior).length]? = some x.access := by
  obtain ⟨tail, records⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have accessList : RowEvent.accesses d.events =
      RowEvent.accesses x.prior ++ x.access :: RowEvent.accesses tail := by
    rw [records]
    have one := x.advance.one_access
    unfold RowEvent.accesses at one ⊢
    rw [List.filterMap_append, List.filterMap_append, one, List.append_assoc]
    rfl
  rw [accessList, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem access_at_static (d : RowRun C P Ty) {i : Nat} {sa : SAccess Ty}
    (static : (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some sa) :
    ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = i ∧
      (RowEvent.accesses d.events)[i]? = some x.access ∧ x.positionFacts sa := by
  have lt := (List.getElem?_eq_some_iff.mp static).1
  rw [← d.access_count] at lt
  obtain ⟨x, count⟩ := d.access_at i lt
  obtain ⟨⟨pre, e, other, atEvent⟩, facts⟩ := x.positions
  have same := RowAccess.static_at atEvent
  rw [count, static] at same
  have atStatic := facts pre e other atEvent
  rw [← Option.some.inj same] at atStatic
  exact ⟨x, count, by simpa only [count] using x.traceAccess, atStatic⟩

omit [DecidableEq Ty] in
private theorem access_marks {tc : TypeCells Ty} {val : Valuation} {entry now : Store}
    {act : ActId} {dests : List Place} {a : Access} {sa : SAccess Ty}
    (matched : accessMatches tc val entry now act dests a sa = true) :
    a.kind = sa.kind ∧ a.updateTarget = sa.updateTarget := by
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
  exact matched.1.1

private theorem read_keeps {r : StrandReach} {row next : Row P} {before after : Store}
    {a : Access} {added : List RowEvent} (advance : RowAdvance r row before a added next after)
    (kind : a.kind = .read) : after = before ∧ added = [.access a none] := by
  cases advance with
  | read => exact ⟨rfl, rfl⟩
  | consume h => rw [h] at kind; cases kind
  | write h => rw [h] at kind; cases kind
  | claim h => rw [h] at kind; cases kind

/-- Each cut in the read block has the incoming store and reference lookup. -/
theorem read_prefix (d : RowRun C P Ty) {row : Row P} {s : Store}
    {origin : List RowEvent} (start : RowPrefix d.st.reach
      (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s origin)
    (n : Nat) (reads : ∀ i < n, ∃ sa,
      (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses origin).length + i]? = some sa ∧
      sa.kind = .read) :
    ∀ k ≤ n, ∃ row' records, RowPrefix d.st.reach
      (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row' s records ∧
      (RowEvent.accesses records).length = (RowEvent.accesses origin).length + k ∧
      boundSoFar d.f.act records = boundSoFar d.f.act origin := by
  intro k
  induction k with
  | zero => intro _; exact ⟨row, origin, start, (Nat.add_zero _).symm, rfl⟩
  | succ k ih =>
    intro le
    obtain ⟨row', records, path, length, refs⟩ := ih (by omega)
    obtain ⟨sa, static, kind⟩ := reads k (by omega)
    obtain ⟨x, count, _, _, matched, _⟩ := access_at_static d static
    obtain ⟨before, prior⟩ := x.path.same_cut d.f.point path (count.trans length.symm)
    obtain ⟨after, added⟩ := read_keeps x.advance ((access_marks matched).1.trans kind)
    have next := RowPrefix.step x.path x.advance
    rw [after, before] at next
    refine ⟨x.next, x.prior ++ x.added, next, ?_, ?_⟩
    · unfold RowEvent.accesses
      rw [List.filterMap_append]
      change (RowEvent.accesses x.prior ++ RowEvent.accesses x.added).length = _
      rw [x.advance.one_access, List.length_append, count]
      rfl
    · simpa [added, prior, boundSoFar, List.foldl_append] using refs

omit [DecidableEq Ty] in
private theorem measure_selection {tc : TypeCells Ty} {val : Valuation} {entry s : Store}
    {act : ActId} {refs : List (String × Option Sel)} {b : Body Ty} {p : RPlace Ty}
    {word : Nat} {a : Place} (other : word ≠ Layout.len)
    (held : ∃ sel, resolvePlaceWith (formationStep tc val s) b (formationStore entry s act p.root)
      act refs (p.extend [.measure word]) = some sel ∧ a ∈ sel.places) :
    ∃ q, resolvePlaceWith (formationStep tc val s) b (formationStore entry s act p.root)
      act refs p = some (.one q) ∧ a = q.below [word] := by
  obtain ⟨sel, formed, mem⟩ := held
  rw [resolve_final_step _ _ _ _ _ _ _ (by simp)] at formed
  cases base : resolvePlaceWith (formationStep tc val s) b (formationStore entry s act p.root) act refs p with
  | none => simp [base] at formed
  | some selection =>
    cases selection with
    | elems q es =>
      have ne : (word == Layout.len) = false := beq_eq_false_iff_ne.mpr other
      simp [base, formationStep, Sel.stepBound, Sel.stepShaped, selStep, ne] at formed
    | one q =>
      simp [base, formationStep, Sel.stepBound, Sel.stepShaped, selStep] at formed
      subst sel
      exact ⟨q, rfl, by simpa [Sel.places] using mem⟩

omit [DecidableEq Ty] in
private theorem measure_at {tc : TypeCells Ty} {val : Valuation} {entry s : Store}
    {act : ActId} {refs : List (String × Option Sel)} {b : Body Ty} {p : RPlace Ty}
    {word : Nat} {a q : Place}
    (base : resolvePlaceWith (formationStep tc val s) b (formationStore entry s act p.root)
      act refs p = some (.one q))
    (held : ∃ sel, resolvePlaceWith (formationStep tc val s) b (formationStore entry s act p.root)
      act refs (p.extend [.measure word]) = some sel ∧ a ∈ sel.places) :
    a = q.below [word] := by
  obtain ⟨sel, formed, mem⟩ := held
  rw [resolve_final_step _ _ _ _ _ _ _ (by simp), base] at formed
  simp [formationStep, Sel.stepBound, Sel.stepShaped, selStep] at formed
  subst sel
  simpa [Sel.places] using mem

/-- The comparison uses the place component of the checked operand. -/
private theorem operand_selected {d : RowRun C P Ty} {x : RowAccess d} {sa : SAccess Ty}
    {p : RPlace Ty} (checked : x.operandAt sa) (place : sa.place = some p) :
    ∃ sel, resolvePlaceWith (formationStep d.R.tc (d.R.val d.m d.f) x.before) d.b
      (formationStore d.m.store x.before d.f.act p.root) d.f.act (boundSoFar d.f.act x.prior) p = some sel ∧
      x.access.place ∈ sel.places := by
  obtain ⟨sel, resolved, member, _, _⟩ := checked p place
  exact ⟨sel, resolved, member⟩

private theorem take_from_get {α : Type} (xs ys : List α)
    (same : ∀ i < ys.length, xs[i]? = ys[i]?) : xs.take ys.length = ys := by
  induction ys generalizing xs with
  | nil => rfl
  | cons a ys ih =>
    cases xs with
    | nil => have first := same 0 (by simp); simp at first
    | cons b xs =>
      have first := same 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at first
      subst b
      rw [List.length_cons, List.take_succ_cons]
      congr 1
      exact ih xs (fun i lt => same (i + 1) (by simpa using lt))

/-- The slot an end take empties is one of the window's slots. -/
theorem last_slot {tc : TypeCells Ty} {val : Valuation} {s : Store} {q a : Place} {t : Ty} {last : Sel}
    (selected : formationStep tc val s (.one q) (.part t .last) = some last) (mem : a ∈ last.places) :
    ∃ i, a = q.below [Layout.slots, i] := by
  have step := (formation_ok selected).1
  rw [ov_step_some] at step
  cases ht : descriptor s q with
  | none => simp [selStep, ht] at step
  | some words =>
    obtain ⟨len, head, cap⟩ := words
    simp only [selStep, ht, Option.map_some, Option.some.injEq] at step
    rw [← step] at mem
    exact ov_slotsOf_slotPlaces _ _ _ _ _ _ mem

/-- Clearing a part of an owned value leaves each reference a root holds as
it was. -/
private theorem references_kept {s u : Store} {a : Place} (put : s.put a none = some u)
    (inside : a.path ≠ []) (r : Root) (q : Place) :
    (u.root? r == some (.ref q)) = (s.root? r == some (.ref q)) := by
  cases path : a.path with
  | nil => exact absurd path inside
  | cons i rest =>
    obtain ⟨v, v', _, old, _, eq⟩ := FrameStep.put_cons path put
    by_cases same : r = a.root
    · have new : u.root? a.root = some (.owned v') := by rw [eq, Store.root?_setRoot_self]
      rw [same, old, new]
      first | rfl | simp
    · rw [eq, Store.root?_setRoot_other _ _ same]

/-- The consumption of a part, with the types of the roots in the store it
leaves: what `CallReplay.Walk.before` reads. It binds no reference. -/
private theorem take_clear {d : RowRun C P Ty} (k : RowAccess d) {sa : SAccess Ty} {p : RPlace Ty}
    (operand : k.operandAt sa) (place : sa.place = some p) (kind : k.access.kind = .consume)
    (inside : k.access.place.path ≠ []) :
    CallReplay.Clear d.R.tc (d.R.rootTy d.st.frames k.after) k.before k.after k.access.place ∧
      boundSoFar d.f.act (k.prior ++ k.added) = boundSoFar d.f.act k.prior := by
  obtain ⟨put, ⟨v, get⟩, refs⟩ : k.before.put k.access.place none = some k.after ∧
      (∃ v, k.before.get? k.access.place = some v) ∧
      boundSoFar d.f.act (k.prior ++ k.added) = boundSoFar d.f.act k.prior := by
    have step := k.advance
    generalize k.added = added at step ⊢
    generalize k.next = next at step
    generalize k.row = row at step
    generalize k.after = after at step ⊢
    generalize k.before = before at step ⊢
    generalize k.access = a at step kind ⊢
    cases step with
    | read h => rw [h] at kind; cases kind
    | consume _ _ get put => exact ⟨put, ⟨_, get⟩, (boundSoFar_append _ _ _).trans rfl⟩
    | write h => rw [h] at kind; cases kind
    | claim h => rw [h] at kind; cases kind
  have types : d.R.rootTy d.st.frames k.after = d.R.rootTy d.st.frames k.before := by
    funext r
    cases r <;> try rfl
    unfold Realized.rootTy stackRootTy
    simp only [references_kept put inside]
  refine ⟨⟨put, .inr ?_⟩, refs⟩
  obtain ⟨_, _, _, _, typed⟩ := operand p place
  have notRead : (k.access.kind == .read) = false := by rw [kind]; rfl
  simp only [RowEdit.editTyped, notRead, Bool.false_eq_true, ite_false] at typed
  have addr : ∃ t, RowEdit.addressTy d.R.tc k.before (d.R.rootTy d.st.frames k.before) k.access.place = some t := by
    split at typed
    · simp [kind] at typed
    · obtain ⟨t, _, addr⟩ := any_witness typed
      exact ⟨t, beq_iff_eq.mp addr⟩
  obtain ⟨t, addr⟩ := addr
  suffices ∃ w, v = .owned w by
    obtain ⟨w, rfl⟩ := this
    exact ⟨w, t, get, by rw [types]; exact addr⟩
  unfold Store.get? at get
  split at get
  · contradiction
  · obtain ⟨w, _, eq⟩ := Option.map_eq_some_iff.mp get
    exact ⟨w, eq.symm⟩
  · contradiction

/-- A written place that resolves after a consumption resolves to the same
selection before it. -/
private theorem resolved_before {tc : TypeCells Ty} {val : Valuation} {rt : Root → Option Ty}
    {entry s u : Store} {a : Place} {b : Body Ty} {act : ActId} {refs : List (String × Option Sel)}
    {p : RPlace Ty} {x : Sel} (law : LawfulCells tc) (take : CallReplay.Clear tc rt s u a)
    (after : resolvePlaceWith (RowEdit.freshStep tc val u rt) b (formationStore entry u act p.root) act refs p =
      some x) :
    resolvePlaceWith (formationStep tc val s) b (formationStore entry s act p.root) act refs p = some x := by
  have walk (ss : List (StepR Ty)) (o o' : Option Sel) (start : ∀ y, o = some y → o' = some y)
      (h : ss.foldl (fun (o : Option Sel) a => o.bind fun z => RowEdit.freshStep tc val u rt z a) o = some x) :
      ss.foldl (fun (o : Option Sel) a => o.bind fun z => formationStep tc val s z a) o' = some x := by
    cases o with
    | none =>
      have absent := RowEdit.fresh_fold ss none h
      rw [ov_formation_none] at absent
      contradiction
    | some y =>
      rw [start y rfl]
      exact ((CallReplay.Walk.of_fresh h).before law take).steps
  have kept {r : Root} {held : Held} {ts : List Place} (h : u.root? r = some held)
      (targets : held.targets = some ts) : s.root? r = some held := by
    rcases reference_after_put take.put h targets with h | ⟨_, h⟩
    · exact h
    · cases h
  have root : ∀ (r : SRoot) (y : Sel), rootSel (formationStore entry u act r) act r = some y →
      rootSel (formationStore entry s act r) act r = some y := by
    intro r y h
    cases r with
    | binding | constant => exact h
    | refParam name =>
      simp only [formationStore, rootSel, Store.root?_setRoot_self] at h ⊢
      exact h
    | state name =>
      simp only [formationStore, rootSel] at h ⊢
      split at h
      · rename_i o ks held
        rw [kept (ts := [⟨.state o, []⟩]) held rfl]
        exact h
      · contradiction
  obtain ⟨r, steps⟩ := p
  unfold resolvePlaceWith at after ⊢
  cases r with
  | refParam name => exact walk _ _ _ (root (.refParam name)) after
  | constant name => exact walk _ _ _ (root (.constant name)) after
  | state name => exact walk _ _ _ (root (.state name)) after
  | binding name =>
    cases steps with
    | nil => exact walk [] _ _ (root (.binding name)) after
    | cons step ss =>
      cases step <;> try exact walk _ _ _ (root (.binding name)) after
      by_cases ref : b.isRef name = true
      · simp only [ite_eq_left ref] at after ⊢
        refine walk ss _ _ (fun y h => ?_) after
        cases bound : refs.lookup name with
        | some sel => rw [bound] at h; exact h
        | none =>
          rw [bound] at h
          obtain ⟨held, stored, picked⟩ := Option.bind_eq_some_iff.mp h
          have targets : ∃ ts, held.targets = some ts := by
            cases held <;> first | exact ⟨_, rfl⟩ | cases picked
          obtain ⟨ts, targets⟩ := targets
          exact Option.bind_eq_some_iff.mpr ⟨held, kept stored targets, picked⟩
      · simp only [ite_eq_right ref] at after ⊢
        exact walk _ _ _ (root (.binding name)) after

/-- The end take's access positions and its store before the first length
read and the slot consumption. The length write follows the consumption at
once; the result write comes last. -/
structure RowRun.TakeAccesses (d : RowRun C P Ty) (pre : List (Ev Ty)) (p : RPlace Ty)
    (dest : String) (s : Store) (prior : List RowEvent) where
  start : Nat
  startAt : start = (d.captures pre).accesses +
    (resolveAccesses d.widths d.context (d.captures pre).input p).length
  len : RowAccess d
  take : RowAccess d
  put : RowAccess d
  shorten : RowAccess d
  lenIndex : (RowEvent.accesses len.prior).length = start
  takeIndex : (RowEvent.accesses take.prior).length = start + 3
  putIndex : (RowEvent.accesses put.prior).length = start + 5
  shortenIndex : (RowEvent.accesses shorten.prior).length = start + 4
  lenEvent : len.atEvent pre (.pop p dest) (wordRead (resolve (d.captures pre).input p) p Layout.len)
  lenStore : len.before = s
  lenRefs : boundSoFar d.f.act len.prior = boundSoFar d.f.act prior
  takeStore : take.before = s
  takeRefs : boundSoFar d.f.act take.prior = boundSoFar d.f.act prior
  accesses : ∀ (x : RowAccess d) (sa : SAccess Ty), x.atEvent pre (.pop p dest) sa →
    sa.kind ≠ .read → sa.place ≠ none →
    (RowEvent.accesses x.prior).length = start + 3 ∨ (RowEvent.accesses x.prior).length = start + 4
  agrees : d.endTake pre p dest s prior
  windowTy : Ty
  takeOperand : take.operandAt ⟨.consume, (resolve (d.captures pre).input p).map
      (·.extend [.part windowTy .last]), false, some (p.extend [.part windowTy .last]), none⟩
  shortenOperand : shorten.operandAt { wordRead (resolve (d.captures pre).input p) p Layout.len with kind := .write }
  window : Place
  type : d.b.placeTy d.R.tc p = some windowTy
  resolves : resolvePlaceWith (formationStep d.R.tc (d.R.val d.m d.f) s) d.b
    (formationStore d.m.store s d.f.act p.root) d.f.act (boundSoFar d.f.act prior) p = some (.one window)
  slot : ∃ last, formationStep d.R.tc (d.R.val d.m d.f) s (.one window) (.part windowTy .last) = some last ∧
    take.access.place ∈ last.places
  takeKind : take.access.kind = .consume
  takeMark : take.access.updateTarget = false
  putPlace : put.access.place = Place.binding d.f.act dest
  shortenKind : shorten.access.kind = .write
  shortenPlace : shorten.access.place = window.below [Layout.len]

theorem RowRun.take_accesses (d : RowRun C P Ty) (pre : List (Ev Ty)) (p : RPlace Ty)
    (dest : String) (post : List (Ev Ty)) (events : d.node.evs = pre ++ .pop p dest :: post)
    (s : Store) (prior : List RowEvent) (boundary : d.boundary pre s prior) :
    Nonempty (d.TakeAccesses pre p dest s prior) := by
  obtain ⟨_, count, row, path, _⟩ := boundary
  let a := d.captures pre
  let addr := resolveAccesses d.widths d.context a.input p
  let ls := resolve a.input p
  let n := a.accesses + addr.length
  let resultType := d.b.placeTy d.R.tc p
  have typed := d.reached.1
  unfold RealizesProgram at typed
  have typeCheck := callsTyped_at typed.2.2.2.1 d.body (List.mem_of_getElem? d.atNode)
    (show .pop p dest ∈ d.node.evs by rw [events]; simp)
  have someType : ∃ t, resultType = some t := by
    cases ht : resultType with
    | none => simpa [evTyped, ← show resultType = d.b.placeTy d.R.tc p from rfl, ht] using typeCheck.1
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t, type⟩ := someType
  let lenRead := wordRead ls p Layout.len
  let headRead := wordRead ls p Layout.head
  let capRead := wordRead ls p Layout.cap
  let consume : SAccess Ty := ⟨.consume, ls.map (·.extend [.part t .last]), false,
    some (p.extend [.part t .last]), none⟩
  let put : SAccess Ty := ⟨.write, [bindingLoc dest], false, none, none⟩
  let shorten : SAccess Ty := { lenRead with kind := .write }
  let words := [lenRead, headRead, capRead, consume, shorten, put]
  let rest := nodeAccessesFrom d.widths d.context (a.index + 1) ((evStep d.context a.input (.pop p dest)).1) post
  have eventAccesses (i : Nat) : evAccesses d.widths d.context a.input i (.pop p dest) = addr ++ words := by
    have contextType : d.context.body.placeTy d.context.tc p = some t := type
    simp only [evAccesses, contextType]
    rfl
  have sequence : nodeAccesses d.widths d.context d.input d.node.evs =
      nodeAccesses d.widths d.context d.input pre ++ (addr ++ words) ++ rest := by
    have splitAt := (d.capturePositions pre).2.2.2 (.pop p dest :: post)
    rw [events, splitAt, nodeAccessesFrom]
    change _ ++ (evAccesses d.widths d.context a.input a.index (.pop p dest) ++ rest) = _
    simp only [eventAccesses, List.append_assoc]
  have prefixCount : a.accesses = (RowEvent.accesses prior).length :=
    (d.capturePositions pre).2.1.trans count.symm
  have sequence_at (i : Nat) (hi : i < words.length) :
      (nodeAccesses d.widths d.context d.input d.node.evs)[n + i]? = words[i]? := by
    have append : nodeAccesses d.widths d.context d.input d.node.evs =
        (nodeAccesses d.widths d.context d.input pre ++ addr) ++ (words ++ rest) := by
      simpa only [List.append_assoc] using sequence
    rw [append]
    have length : (nodeAccesses d.widths d.context d.input pre ++ addr).length = n := by
      simpa only [List.length_append] using congrArg (· + addr.length) (d.capturePositions pre).2.1.symm
    rw [List.getElem?_append_right (by omega), length, show n + i - n = i by omega,
      List.getElem?_append_left hi]
  have allReads : ∀ i < addr.length + 3, ∃ sa,
      (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses prior).length + i]? = some sa ∧
      sa.kind = .read := by
    let reads := addr ++ [lenRead, headRead, capRead]
    have seq : nodeAccesses d.widths d.context d.input d.node.evs =
        nodeAccesses d.widths d.context d.input pre ++ (reads ++ ([consume, shorten, put] ++ rest)) := by
      simpa only [words, reads, List.append_assoc, List.cons_append, List.nil_append] using sequence
    intro i hi
    have lt : i < reads.length := by simpa [reads] using hi
    refine ⟨reads[i], ?_, ?_⟩
    · have length : (nodeAccesses d.widths d.context d.input pre).length = (RowEvent.accesses prior).length :=
        count.symm
      rw [seq, List.getElem?_append_right (by omega), length,
        show (RowEvent.accesses prior).length + i - (RowEvent.accesses prior).length = i by omega,
        List.getElem?_append_left lt, List.getElem?_eq_getElem lt]
    · have member := List.getElem_mem lt
      rcases List.mem_append.mp member with ha | h
      · exact resolveAccesses_read ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> rw [h] <;> rfl
  have incoming (x : RowAccess d) (i : Nat) (le : i ≤ addr.length + 3)
      (index : (RowEvent.accesses x.prior).length = a.accesses + i) :
      x.before = s ∧ boundSoFar d.f.act x.prior = boundSoFar d.f.act prior := by
    obtain ⟨_, records, cut, length, refs⟩ := read_prefix d path _ allReads i le
    have eq : (RowEvent.accesses x.prior).length = (RowEvent.accesses records).length := by
      omega
    obtain ⟨sameStore, sameRecords⟩ := x.path.same_cut d.f.point cut eq
    exact ⟨sameStore, by simpa only [sameRecords] using refs⟩
  have six : words.length = 6 := rfl
  obtain ⟨l, lIndex, lAt, lFacts⟩ := access_at_static d ((sequence_at 0 (by omega)).trans rfl)
  obtain ⟨h, hIndex, hAt, hFacts⟩ := access_at_static d ((sequence_at 1 (by omega)).trans rfl)
  obtain ⟨c, cIndex, cAt, cFacts⟩ := access_at_static d ((sequence_at 2 (by omega)).trans rfl)
  obtain ⟨k, kIndex, kAt, kFacts⟩ := access_at_static d ((sequence_at 3 (by omega)).trans rfl)
  obtain ⟨w, wIndex, wAt, wFacts⟩ := access_at_static d ((sequence_at 4 (by omega)).trans rfl)
  obtain ⟨u, uIndex, uAt, uFacts⟩ := access_at_static d ((sequence_at 5 (by omega)).trans rfl)
  obtain ⟨lStore, lRefs⟩ := incoming l addr.length (by omega) (by simpa [n] using lIndex)
  obtain ⟨hStore, hRefs⟩ := incoming h (addr.length + 1) (by omega) (by simpa [n, Nat.add_assoc] using hIndex)
  obtain ⟨cStore, cRefs⟩ := incoming c (addr.length + 2) (by omega) (by simpa [n, Nat.add_assoc] using cIndex)
  obtain ⟨kStore, kRefs⟩ := incoming k (addr.length + 3) (by omega) (by simpa [n, Nat.add_assoc] using kIndex)
  have lengthHeld := operand_selected lFacts.2.2.2 rfl
  rw [lStore, lRefs] at lengthHeld
  have headHeld := operand_selected hFacts.2.2.2 rfl
  rw [hStore, hRefs] at headHeld
  obtain ⟨q, resolved, _⟩ := measure_selection (by decide) headHeld
  have lPlace := measure_at resolved lengthHeld
  have capHeld := operand_selected cFacts.2.2.2 rfl
  rw [cStore, cRefs] at capHeld
  have takeHeld := operand_selected kFacts.2.2.2 rfl
  rw [kStore, kRefs, resolve_final_step _ _ _ _ _ _ _ (by simp)] at takeHeld
  simp only [RPlace.extend, resolved, Option.bind_some] at takeHeld
  obtain ⟨last, lastSel, lastPlace⟩ := takeHeld
  have putPlace := uFacts.2.1
  simp only [put, accessMatches, Bool.and_eq_true, List.any_cons, List.any_nil, Bool.or_false] at putPlace
  have updated : u.access.place = Place.binding d.f.act dest := by
    simpa [bindingLoc, concretizesB, concretize, rootSel, Sel.places] using putPlace.2.1
  have block : ((RowEvent.accesses d.events).drop n).take 6 =
      [l.access, h.access, c.access, k.access, w.access, u.access] := by
    refine take_from_get _ [l.access, h.access, c.access, k.access, w.access, u.access] ?_
    intro j hj
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
      simp only [List.length_cons, List.length_nil] at hj
      omega
    rw [List.getElem?_drop]
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lAt
    · exact hAt
    · exact cAt
    · exact kAt
    · exact wAt
    · exact uAt
  have atLength : l.atEvent pre (.pop p dest) lenRead := by
    exact ⟨post, addr, [headRead, capRead, consume, shorten, put], events,
      eventAccesses _, by simpa only [Nat.add_zero] using lIndex⟩
  have edits (x : RowAccess d) (sa : SAccess Ty) (hx : x.atEvent pre (.pop p dest) sa)
      (kind : sa.kind ≠ .read) (place : sa.place ≠ none) :
      (RowEvent.accesses x.prior).length = n + 3 ∨ (RowEvent.accesses x.prior).length = n + 4 := by
    obtain ⟨_, left, right, _, splitAt, atIndex⟩ := hx
    have onList : (addr ++ words)[left.length]? = some sa := by
      rw [← eventAccesses pre.length, splitAt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    by_cases inAddress : left.length < addr.length
    · rw [List.getElem?_append_left inAddress] at onList
      exact False.elim (kind (resolveAccesses_read (List.mem_of_getElem? onList)))
    rw [List.getElem?_append_right (by omega)] at onList
    have within := (List.getElem?_eq_some_iff.mp onList).1
    let i := left.length - addr.length
    change i < words.length at within
    rw [six] at within
    have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    change words[i]? = some sa at onList
    have index : (RowEvent.accesses x.prior).length = n + i := by
      change (RowEvent.accesses x.prior).length = a.accesses + addr.length + (left.length - addr.length)
      rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt inAddress)]
      exact atIndex
    rcases pos with hi | hi | hi | hi | hi | hi <;> rw [hi] at onList index
    · exact False.elim (kind (congrArg SAccess.kind (Option.some.inj onList).symm))
    · exact False.elim (kind (congrArg SAccess.kind (Option.some.inj onList).symm))
    · exact False.elim (kind (congrArg SAccess.kind (Option.some.inj onList).symm))
    · exact .inl index
    · exact .inr index
    · exact False.elim (place (congrArg SAccess.place (Option.some.inj onList).symm))
  have takeKind := (access_marks kFacts.2.1).1
  have takeMark := (access_marks kFacts.2.1).2
  have shortenKind := (access_marks wFacts.2.1).1
  have shortenPlace : w.access.place = q.below [Layout.len] := by
    obtain ⟨i, slot⟩ := last_slot lastSel lastPlace
    obtain ⟨clear, refs⟩ := take_clear k kFacts.2.2.2 rfl takeKind (by simp [slot, Place.below])
    have count : (RowEvent.accesses w.prior).length = (RowEvent.accesses (k.prior ++ k.added)).length := by
      have records : RowEvent.accesses (k.prior ++ k.added) = RowEvent.accesses k.prior ++ [k.access] := by
        rw [← k.advance.one_access]
        exact List.filterMap_append
      rw [records, List.length_append, List.length_singleton]
      omega
    obtain ⟨wStore, wPrior⟩ := w.path.same_cut d.f.point (k.path.step k.advance) count
    obtain ⟨sel, _, mem, fresh, _⟩ := wFacts.2.2.2 (p.extend [.measure Layout.len]) rfl
    rw [wStore, wPrior, refs, kRefs] at fresh
    have law : LawfulCells d.R.tc := typed.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold RowEdit.fresh at fresh
    have before := resolved_before (p := p.extend [.measure Layout.len]) law clear fresh
    rw [kStore] at before
    exact measure_at resolved ⟨sel, before, mem⟩
  refine ⟨⟨n, rfl, l, k, u, w, by simpa only [Nat.add_zero] using lIndex,
    kIndex, uIndex, wIndex, atLength, lStore, lRefs, kStore, kRefs, edits, ?_, t, kFacts.2.2.2, wFacts.2.2.2, q, type,
    resolved, ⟨last, lastSel, lastPlace⟩, takeKind, takeMark, updated, shortenKind, shortenPlace⟩⟩
  exact ⟨t, q, last, l.access, h.access, c.access, k.access, w.access, u.access,
    type, resolved, lastSel, block, lPlace, measure_at resolved headHeld, measure_at resolved capHeld,
    takeKind, takeMark, lastPlace, updated, shortenKind, shortenPlace⟩

/-- A location of a take's operand holds the window it takes from, where a
write may reach it. -/
theorem RowRun.TakeAccesses.stored {d : RowRun C P Ty} {pre : List (Ev Ty)} {p : RPlace Ty} {dest : String}
    {s : Store} {prior : List RowEvent} (k : d.TakeAccesses pre p dest s prior) {post : List (Ev Ty)}
    (events : d.node.evs = pre ++ .pop p dest :: post) :
    ∃ l ∈ resolve (d.captures pre).input p,
      l.stored d.R.tc (d.R.val d.m d.f) s d.f.act k.window = true := by
  have check := d.take_position pre p dest post events
  dsimp only at check
  rw [← k.startAt] at check
  obtain ⟨now, len, snap, lenAt, l, mem, stored⟩ := check
  have before := k.len.path.storeBefore
  rw [k.lenIndex, k.lenStore] at before
  obtain rfl : s = now := Option.some.inj (before.symm.trans snap)
  have agrees := k.agrees
  unfold RowRun.endTake at agrees
  dsimp only at agrees
  rw [← k.startAt] at agrees
  obtain ⟨_, q, _, a, _, _, _, _, _, _, resolved, _, block, place, _⟩ := agrees
  obtain rfl : q = k.window := Sel.one.inj (Option.some.inj (resolved.symm.trans k.resolves))
  have first := congrArg (fun xs => xs[0]?) block
  simp only [List.getElem?_take, List.getElem?_drop, Nat.add_zero] at first
  obtain rfl : len = a := Option.some.inj (lenAt.symm.trans (by simpa using first))
  refine ⟨l, mem, ?_⟩
  simpa [place, Place.below] using stored

private theorem take_agrees (d : RowRun C P Ty) (pre : List (Ev Ty)) (p : RPlace Ty)
    (dest : String) (post : List (Ev Ty)) (events : d.node.evs = pre ++ .pop p dest :: post)
    (s : Store) (prior : List RowEvent) (boundary : d.boundary pre s prior) :
    d.endTake pre p dest s prior := by
  obtain ⟨take⟩ := d.take_accesses pre p dest post events s prior boundary
  exact take.agrees

theorem RowContext.grounded (d : RowContext C P Ty) (p q : RPlace Ty)
    (answer : d.context.proves (.apart p q) = true) :
    apartGround d.context.tc d.context.proves d.context.body (d.R.val d.m d.f)
      d.m.store d.f.act p q = true := by
  have allSteps := d.reached.1
  unfold RealizesProgram at allSteps
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, step, _⟩ := allSteps
  obtain ⟨fn, j, point, _, _, ground⟩ := step d.m d.strand d.st d.f d.running
  rw [d.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  obtain ⟨body, lookup, answer'⟩ := ground p q answer
  rw [d.body] at lookup
  cases lookup
  exact answer'

theorem rowPrefixWindows : RowPrefixWindows := by
  intro C P Ty _ _ d
  have current (store : Store) (opened : StatesOpened d.context.body d.m.store store d.f.act) :
      RowComparisons d.context (d.R.val d.m d.f) d.m.store store d.f.act := by
    intro p q x y answer px qy
    refine groundedComparison (extra := []) opened ?_ ?_ px qy
    · simpa [RPlace.extend] using d.grounded p q answer
    · intro name write e v cover _
      simpa [RPlace.extend] using cover
  exact ⟨fun pre s prior boundary p dest post events => take_agrees d.toRowRun pre p dest post events s prior boundary,
    fun x => current x.before (StatesApart.at_access d x), current d.store (StatesApart.at_end d.toRowRun)⟩

end

end Kernel
