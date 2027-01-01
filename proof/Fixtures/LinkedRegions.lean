import Whitefoot.DescribeStatements.Premises
import Fixtures.SuppliedCallStates
import Whitefoot.ChapterSettingProof.WindowLayout
import Whitefoot.ChapterSettingProof.Layout
import Whitefoot.StateProof.TypedPath
import Whitefoot.OwnProofs.RowSteps

/-! # Physical interpretation of the linked fixed-capacity window rows -/

namespace SuppliedCallConditions.LinkedRegions
open Kernel RegionReads SuppliedCallStates

local instance : DecidableEq Ty := Ty.decEq

def window (n : Nat) : Ty := Ty.prelude "Slots" [.int 8 false] [.lit n]

variable (I : ChapterInput) (capacity : Nat)

theorem beside : WordsBesideSlots I.chapterSetting (.owned (window capacity)) := by
  intro a q wd mem
  obtain ⟨i, rfl, ne⟩ := ChapterInput.lookupPaths_words (I := I) (ty := .owned (window capacity)) (q := q) mem
  refine ⟨i, [], rfl, ne, ?_⟩
  intro eq
  subst i
  cases q with
  | slot z | segment z => exact .inl rfl
  | rowSlots sel => exact .inr (.inl ⟨sel, rfl⟩)
  | measure m =>
    refine .inr (.inr ⟨m, rfl, ?_⟩)
    rcases List.mem_append.mp mem with first | extra
    · exact Option.mem_toList.mp first
    · change [Layout.len] ∈ (if m == "len" then ([] : List Path) else []) at extra
      split at extra <;> cases extra

private theorem read_word {a : Owned} {i n : Nat} (h : a.wordAt i = some n) :
    wordIn a i = some n := by
  unfold Owned.wordAt at h
  split at h
  · rename_i z eq
    split at h
    · simp only [wordIn, eq]
      exact h
    · cases h
  · cases h

private theorem selected {a : Owned} {w : WinPart} {idx : String → Option Int} {ks : List Nat}
    (hit : I.rowSlots (.owned (window capacity)) a (.window (partWord w)) idx = some ks) :
    ∃ n h c, wordIn a Layout.len = some n ∧ wordIn a Layout.head = some h ∧ wordIn a Layout.cap = some c ∧
      ks = (partOffsets w n c).map ((I.cells.subscript (window capacity)).slot h c) := by
  change ((a.wordAt Layout.head).bind fun h => (a.wordAt Layout.cap).bind fun c =>
    (I.rowOffsets (window capacity) a c idx (.window (partWord w))).map
      (·.map ((I.cells.subscript (window capacity)).slot h c))) = some ks at hit
  obtain ⟨h, hh, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨c, hc, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨os, hs, rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [ChapterInput.rowOffsets] at hs
  obtain ⟨n, hn, hs⟩ := Option.bind_eq_some_iff.mp hs
  refine ⟨n, h, c, read_word hn, read_word hh, read_word hc, ?_⟩
  split at hs
  · rw [show windowPart? (partWord w) = some w by cases w <;> rfl] at hs
    cases hs
    rfl
  · cases hs

theorem alike : WindowAlike I.chapterSetting I.cells (Shaped I.cells) (window capacity)
    (.owned (window capacity)) (.owned (.int 8 false)) where
  element := rfl
  sequence := rfl
  layout := beside I capacity
  words := by
    intro a shape
    unfold Shaped at shape
    obtain ⟨_, _, _, _, n, _, _, c, _, _, h, _, _, _, _, rfl⟩ := window_form shape
    exact ⟨n.toNat, h.toNat, c.toNat, rfl, rfl, rfl, fun _ => (window_iff.mp shape).1.2.1⟩
  window := by
    intro _ a n h c _ hn hh hc w idx ks hit
    obtain ⟨_, _, _, en, eh, ec, eq⟩ := selected I capacity (w := w) (idx := idx) (a := a) hit
    cases hn.symm.trans en
    cases hh.symm.trans eh
    cases hc.symm.trans ec
    exact eq

private theorem exact_word {a : Owned} {i n : Nat} (atWord : a.at? [i] = some (u64V n))
    (valid : (a.wordAt i).isSome = true) : a.wordAt i = some n := by
  simp [Owned.wordAt, atWord, u64V] at valid ⊢
  exact valid

theorem slots (w : WinPart) (idx : String → Option Int) :
    SlotsGiven I.chapterSetting I.cells.overModes (.owned (window capacity)) (.window (partWord w)) idx
      fun _ n c => partOffsets w n c := by
  intro a typed
  have cells := ChapterInput.window_cells (I := I) (t := (window capacity)) (s := .slotsConst) rfl rfl
  have words := ChapterInput.window_words cells (a := a) typed
  obtain ⟨⟨n, hn⟩, ⟨c, hc⟩, _⟩ := words.stored
  obtain ⟨h, hh⟩ := words.head
  have len := exact_word hn (words.valid _ (by simp))
  have head := exact_word hh (words.valid _ (by simp))
  have cap := exact_word hc (words.valid _ (by simp))
  have shape := StateProof.TypedPath.shaped_of_fit (tc := I.cells) (b := (window capacity)) (e := .int 8 false)
    (m := a.size + 1) (w := a) rfl rfl rfl typed
  obtain ⟨_, _, _, en, eh, ec, le⟩ := (alike I capacity).words a shape
  cases (read_word len).symm.trans en
  cases (read_word cap).symm.trans ec
  refine ⟨n, h, c, hn, hh, hc, ?_⟩
  change ((a.wordAt Layout.head).bind fun d => (a.wordAt Layout.cap).bind fun k =>
    (I.rowOffsets (window capacity) a k idx (.window (partWord w))).map
      (·.map ((I.cells.subscript (window capacity)).slot d k))) = _
  simp only [head, cap, Option.bind_some, ChapterInput.rowOffsets, len, cells.window, le cells.plain,
    decide_true, Bool.and_self, ↓reduceIte, show windowPart? (partWord w) = some w by cases w <;> rfl]
  <;> rfl

def view (I : ChapterInput) : OverlapAt Ty := {
    tc := I.cells, opened := [], pr := fun _ => false
    resolve := fun path => do
      let steps ← path.steps.mapM fun s => match s with
        | .measure "len" => some (StepR.measure Layout.len)
        | .measure "cap" => some (.measure Layout.cap)
        | .part w => some (.part slots1 w)
        | _ => none
      return .path ⟨path.root, steps⟩ }

private theorem measure_goes {d : FormalReads} (mode : d.mode = none)
    (idx : String → Option Int) (v : Valuation) :
    RegionReads.Goes I.chapterSetting I.cells d idx v (.owned (window capacity)) (window capacity) [.measure "len"] [.measure Layout.len] := by
  unfold RegionReads.Goes
  rw [mode]
  exact ⟨.measure (fun _ _ h => (Option.some.inj (show some [Layout.len] = _ from h)).symm)
    (beside I capacity), .measure (u := .int 8 false) _ rfl rfl⟩

variable [TypeSys Ty]

private def measureRow : RowRegion := { path := [], selection := .measure "len" }
private def partRow (w : WinPart) : RowRegion := { path := [], selection := .window (partWord w) }
private def write (x : String) (step : RStep) : Entry := { cat := .writes, root := x, steps := [step] }

private def rowCheck (b : Boundary Ty RelClause) (x : String) (r : RowRegion) : Bool :=
  decide (r = measureRow ∧ write x (.measure "len") ∈ b.row ∧ I.field (.owned (window capacity)) "len" = none) ||
    [WinPart.next, .last, .filled, .free].any fun w =>
      decide (r = partRow w ∧ write x (.part w) ∈ b.row ∧ I.field (.owned (window capacity)) (partWord w) = none)

private def clauseCheck (b : Boundary Ty RelClause) (x : String) (u : ReadUse) : Bool :=
  match u.term with
  | .measure (.deref _) m =>
    decide ((m = "len" ∨ m = "cap") ∧ ∃ w ∈ [true, false],
      (w, (⟨.refParam x, [.measure m]⟩ : CodePath)) ∈ comparedCovers b)
  | _ => false

def checks (b : Boundary Ty RelClause) (d : FormalReads) : Bool :=
  d.mode.isNone && d.rows.all (rowCheck I capacity b d.parameter) &&
    (d.requirements ++ d.postconditions).all (clauseCheck b d.parameter)

structure Resolved (o : OverlapAt Ty) (x : String) (cap : Nat) : Prop where
  len : o.resolve ⟨.refParam x, [.measure "len"]⟩ = some (.path ⟨.refParam x, [.measure Layout.len]⟩)
  capacity : o.resolve ⟨.refParam x, [.measure "cap"]⟩ = some (.path ⟨.refParam x, [.measure Layout.cap]⟩)
  part : ∀ w, o.resolve ⟨.refParam x, [.part w]⟩ = some (.path ⟨.refParam x, [.part (window cap) w]⟩)

private theorem clause_path {b : Boundary Ty RelClause} {d : FormalReads} {o : OverlapAt Ty}
    (res : Resolved o d.parameter capacity) (mode : d.mode = none)
    (eval : Term → Option Int) (v : Valuation) (req : Bool) (u : ReadUse)
    (ok : clauseCheck b d.parameter u = true) :
    ∃ w c ts, (w, c) ∈ comparedCovers b ∧
      o.resolve c = some (.path ⟨.refParam d.parameter, ts⟩) ∧
      RegionReads.Goes I.chapterSetting I.cells d (fun x => eval (.name x)) v (.owned (window capacity)) (window capacity)
        (u.region I.chapterSetting (clausesOf d) req eval) ts := by
  unfold clauseCheck at ok
  split at ok
  · rename_i t m eq
    obtain ⟨hm, w, _, mem⟩ := of_decide_eq_true ok
    unfold ReadUse.region
    rw [eq]
    rcases hm with rfl | rfl
    · exact ⟨w, _, [.measure Layout.len], mem, res.len, measure_goes I capacity mode _ _⟩
    · refine ⟨w, _, [.measure Layout.cap], mem, res.capacity, ?_⟩
      unfold RegionReads.Goes
      rw [mode]
      exact ⟨.measure (m := "cap") (fun _ _ h => (Option.some.inj (show some [Layout.cap] = _ from h)).symm)
        (beside I capacity), .measure (u := .int 8 false) _ rfl rfl⟩
  · cases ok

theorem listed {b : Boundary Ty RelClause} {d : FormalReads} {o : OverlapAt Ty}
    (res : Resolved o d.parameter capacity) (ok : checks I capacity b d = true) :
    EntryListed I.chapterSetting I.cells b o d (.owned (window capacity)) (window capacity) := by
  simp only [checks, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at ok
  obtain ⟨⟨mode, rows⟩, clauses⟩ := ok
  refine ⟨?_, ?_, ?_, fun h => by rw [mode] at h; cases h⟩
  · intro eval v _ r mem
    rcases Bool.or_eq_true_iff.mp (rows r mem) with len | part
    · obtain ⟨rfl, entry, _⟩ := of_decide_eq_true len
      have goes := measure_goes I capacity mode (fun x => eval (.name x)) v
      exact ⟨_, entry, rfl, fun _ => rfl, rfl, [.measure Layout.len], res.len, goes,
        fun _ => ⟨goes, (fun h => nomatch h), fun _ => ⟨_, List.mem_cons_self⟩⟩⟩
    · obtain ⟨w, _, check⟩ := List.any_eq_true.mp part
      obtain ⟨rfl, entry, _⟩ := of_decide_eq_true check
      have goes : RegionReads.Goes I.chapterSetting I.cells d (fun x => eval (.name x)) v (.owned (window capacity)) (window capacity)
          ((partRow w).region eval) [.part (window capacity) w] := by
        rw [show (partRow w).region eval = [.group (.window (partWord w)) []] from RowRegion.region_window eval _]
        unfold RegionReads.Goes
        rw [mode]
        exact ⟨.group (.window (w := w) rfl (alike I capacity)) (.inr rfl) (.nil []),
          .many (u := .int 8 false) rfl rfl rfl rfl (.inr rfl) (fun _ h => absurd h List.not_mem_nil)⟩
      refine ⟨_, entry, rfl, fun _ => rfl, by cases w <;> rfl, [.part (window capacity) w], res.part w, goes,
        fun _ => ⟨goes, fun _ => ?_, (fun h => nomatch h)⟩⟩
      rw [show (partRow w).region eval = [.group (.window (partWord w)) []] from RowRegion.region_window eval _]
      refine ⟨rfl, by simp, by simp, fun z h => ?_, by simp⟩
      simp [RegionReads.observedOffsets] at h
  · intro eval v _ r mem
    right
    simp only [FormalReads.regions, clausesOf, FormalReads.rows, List.append_nil, List.map_nil,
      List.nil_append, List.mem_append, List.mem_map, List.mem_filter] at mem
    rcases mem with ⟨u, ⟨hu, _⟩, rfl⟩ | ⟨u, ⟨hu, _⟩, rfl⟩
    · exact clause_path I capacity res mode eval v true u (clauses u (List.mem_append_left _ hu))
    · exact clause_path I capacity res mode eval v false u (clauses u (List.mem_append_right _ hu))
  · intro r mem
    rcases Bool.or_eq_true_iff.mp (rows r mem) with len | part
    · obtain ⟨rfl, _, field⟩ := of_decide_eq_true len
      refine ⟨trivial, fun base eq => ?_⟩
      cases eq
      exact ⟨field, trivial⟩
    · obtain ⟨w, _, check⟩ := List.any_eq_true.mp part
      obtain ⟨rfl, _, field⟩ := of_decide_eq_true check
      refine ⟨trivial, fun base eq => ?_⟩
      cases eq
      rw [show (partRow w).tail = [.select (.window (partWord w)) []] from RowRegion.tail_window [] _]
      exact ⟨⟨I.cells.overModes, w, rfl, rfl, field, by cases w <;> rfl,
        by cases w <;> rfl, slots I capacity w⟩, fun _ _ => trivial⟩

end SuppliedCallConditions.LinkedRegions
