module

public import Whitefoot.ChapterSettingProof.Layout
public import Whitefoot.DescribeProof.Returns.SavedWalk
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.RegionReads
public import Whitefoot.StateProof.PlacesSeen
public import Whitefoot.StateProof.Selections

/-!
# A slot that still holds a value after only the length changed

A value of a storage type has its values in exactly the slots its words give [WIN-1].
Where two such values differ in no other word, a slot that the first one's words give,
and that holds a value in the second, is given by the second one's words as well. So an
offset that the first length admits is admitted by the second (`admits_kept`), and a page
or a segment still selects the slot (`selected_kept`). The count of segments cannot
change alone, since there is one boundary more than segments [OP-13].
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes

section Words

variable {T : Type} [DecidableEq T] {tc : TypeCells T}

omit [DecidableEq T] in
private theorem bounds_length {total : Int} : ∀ (n : Nat) (low : Int) (ps : Parts),
    boundsUp tc total low n ps = true → ps.length = n + 1
  | 0, _, .full (.int ..) .nil, _ => rfl
  | n + 1, _, .full (.int _ _ z) rest, h =>
    congrArg Nat.succ (bounds_length n z rest (Bool.and_eq_true_iff.1 h).2)
  | 0, _, .nil, h | 0, _, .vacant _, h | _ + 1, _, .nil, h | _ + 1, _, .vacant _, h => by simp [boundsUp] at h
  | 0, _, .full (.int ..) (.full ..), h | 0, _, .full (.int ..) (.vacant _), h => by simp [boundsUp] at h
  | n, _, .full (.float ..) _, h | n, _, .full .unit _, h | n, _, .full (.handle _) _, h
  | n, _, .full (.keyed _) _, h | n, _, .full (.agg ..) _, h => by cases n <;> simp [boundsUp] at h

omit [DecidableEq T] in
private theorem scalar_word (law : LawfulCells tc) {v : Owned} (h : tc.scalar tc.word v = true) :
    ∃ n : Nat, v = .int 64 false n ∧ ∀ (a : Owned) (i : Nat), a.at? [i] = some v → a.wordAt i = some n := by
  rw [law.word_scalar] at h
  cases v with
  | int b s z =>
    have h : (b == 64 && s == false && inRange 64 false z) = true := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, r⟩ := h
    have r : decide (0 ≤ z ∧ z < (2 : Int) ^ 64) = true := r
    obtain ⟨low, high⟩ := of_decide_eq_true r
    refine ⟨z.toNat, by rw [Int.toNat_of_nonneg low], fun a i read => ?_⟩
    unfold Owned.wordAt
    rw [read]
    exact ite_eq_left (show 0 ≤ z ∧ z < 2 ^ 64 from ⟨low, high⟩)
  | _ => exact (Bool.false_ne_true h).elim

/-- What the fit of a storage that is no map says of its words and slots. -/
structure WindowFacts (tc : TypeCells T) (t : T) (v : Owned) (l c d : Nat) : Prop where
  len : v.at? [Layout.len] = some (.int 64 false l)
  cap : v.at? [Layout.cap] = some (.int 64 false c)
  head : v.at? [Layout.head] = some (.int 64 false d)
  words : v.wordAt Layout.len = some l ∧ v.wordAt Layout.cap = some c ∧ v.wordAt Layout.head = some d
  shaped : RegionReads.Shaped tc t v
  bound : filledEnd tc t l c ≤ c
  slots : ∀ k, (v.at? [Layout.slots, k]).isSome = true →
    k ∈ (offsets 0 (filledEnd tc t l c)).map ((tc.subscript t).slot d c)
  whole : tc.segmented t = false → tc.window t = false → l = c
  bounds : tc.segmented t = true → ∃ h k bs, v.at? [Layout.bounds] = some (.agg h k bs) ∧ bs.length = l + 1

theorem window_facts (law : LawfulCells tc) {t e : T} {v : Owned} {n : Nat} (fit : fitsF tc n t v [] = true)
    (elem : tc.elem t = some e) (open_ : (tc.primitive t || tc.handle t) = false) (plain : tc.keyed t = false) :
    ∃ l c d, WindowFacts tc t v l c d := by
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.1 open_
  cases n with
  | zero => simp [fitsF] at fit
  | succ n =>
    obtain ⟨heap, tag, parts, rfl⟩ : ∃ heap tag parts, v = .agg heap tag parts := by
      cases v with
      | agg heap tag parts => exact ⟨_, _, _, rfl⟩
      | _ => simp [fitsF, np, nh] at fit
    simp only [fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, elem, plain] at fit
    obtain ⟨⟨_, _, node⟩, window, _, words⟩ := fit
    obtain ⟨_, _, _, _, len, _, _, cap, _, _, head, sh, st, xs, rest, same⟩ := window_form window
    cases same
    simp only [wordsFit, Bool.and_eq_true] at words
    obtain ⟨⟨wl, wc⟩, wh⟩ := words
    obtain ⟨l, el, sl⟩ := scalar_word law wl
    obtain ⟨c, ec, sc⟩ := scalar_word law wc
    obtain ⟨d, ed, sd⟩ := scalar_word law wh
    cases el
    cases ec
    cases ed
    obtain ⟨⟨size, bound, after⟩, each⟩ := window_iff.1 window
    refine ⟨l, c, d, rfl, rfl, rfl, ⟨sl _ _ rfl, sc _ _ rfl, sd _ _ rfl⟩, ?_, bound, fun k some_ => ?_, fun seg win => ?_, fun seg => ?_⟩
    · exact window_iff.2 ⟨⟨size, bound, after⟩, fun _ _ => rfl⟩
    · have read : (Owned.agg heap tag (.full (.int 64 false l) (.full (.int 64 false c) (.full (.int 64 false d)
          (.full (.agg sh st xs) rest))))).at? [Layout.slots, k] = (xs.get? k).bind id := by
        simp only [Layout.slots, Owned.at?, Parts.get?]
        cases xs.get? k with
        | none => rfl
        | some x => cases x <;> rfl
      rw [read] at some_
      cases got : xs.get? k with
      | none => rw [got] at some_; cases some_
      | some x =>
        cases x with
        | none => rw [got] at some_; cases some_
        | some x =>
          have lt : k < (c : Int).toNat := by
            have := get?_lt _ _ _ got
            omega
          have member := each k lt
          simp only [pathsUnder, List.filterMap_nil, List.contains_nil, Bool.false_or, got] at member
          exact List.contains_iff_mem.1 member
    · unfold afterSlots at after
      split at after
      · simp only [seg, win, Bool.not_false, Bool.true_and, Bool.false_or, beq_iff_eq] at after
        omega
      · simp [seg] at after
      · cases after
    · unfold afterSlots at after
      split at after
      · simp [seg] at after
      · rename_i bh bt bounds _
        have header : headerFits tc t (.full (.int 64 false l) (.full (.int 64 false c) (.full (.int 64 false d)
            (.full (.agg sh st xs) (.full (.agg bh bt bounds) .nil))))) = true := by
          have both := (Bool.and_eq_true_iff.1 node).2
          simpa [elem, plain] using both
        simp only [headerFits, Bool.and_eq_true] at header
        have fits := header.2.2
        unfold boundsFit at fits
        split at fits
        · exact ⟨_, _, _, rfl, by simpa using bounds_length _ _ _ (Bool.and_eq_true_iff.1 fits).2⟩
        · cases fits
      · cases after

/-- Two values of a storage type with the same words, but for the length, where the
second holds a value at the slot `k`. -/
structure LengthEdit (tc : TypeCells T) (t : T) (a b : Owned) (k : Nat) : Prop where
  law : LawfulCells tc
  before : ∃ n, fitsF tc n t a [] = true
  after : ∃ n, fitsF tc n t b [] = true
  elem : (tc.elem t).isSome = true
  open_ : (tc.primitive t || tc.handle t) = false
  plain : tc.keyed t = false
  cap : a.at? [Layout.cap] = b.at? [Layout.cap]
  head : a.at? [Layout.head] = b.at? [Layout.head]
  bounds : a.at? [Layout.bounds] = b.at? [Layout.bounds]
  held : (b.at? [Layout.slots, k]).isSome = true

variable {t : T} {a b : Owned} {k : Nat}

theorem LengthEdit.facts (E : LengthEdit tc t a b k) :
    ∃ l l' c d, WindowFacts tc t a l c d ∧ WindowFacts tc t b l' c d ∧ (tc.segmented t = true → l = l') := by
  obtain ⟨_, before⟩ := E.before
  obtain ⟨_, after⟩ := E.after
  obtain ⟨_, elem⟩ := Option.isSome_iff_exists.1 E.elem
  obtain ⟨l, c, d, A⟩ := window_facts E.law before elem E.open_ E.plain
  obtain ⟨l', c', d', B⟩ := window_facts E.law after elem E.open_ E.plain
  have caps := Option.some.inj (A.cap.symm.trans (E.cap.trans B.cap))
  have heads := Option.some.inj (A.head.symm.trans (E.head.trans B.head))
  obtain rfl : c = c' := by
    injection caps with _ _ eq
    omega
  obtain rfl : d = d' := by
    injection heads with _ _ eq
    omega
  refine ⟨l, l', c, d, A, B, fun seg => ?_⟩
  obtain ⟨_, _, bs, left, size⟩ := A.bounds seg
  obtain ⟨_, _, bs', right, size'⟩ := B.bounds seg
  have eq := Option.some.inj (left.symm.trans (E.bounds.trans right))
  injection eq with _ _ eq
  subst eq
  omega

omit [DecidableEq T] in
theorem WindowFacts.admits {l c d : Nat} (F : WindowFacts tc t a l c d) (z : Int) :
    lengthAdmits (a.at? [Layout.len]) z = decide (0 ≤ z ∧ z < (l : Int)) := by
  rw [F.len]
  rfl

omit [DecidableEq T] in
/-- The slot that the value holds is at an offset below its length. -/
theorem WindowFacts.offset (law : LawfulCells tc) {l c d j : Nat} (F : WindowFacts tc t a l c d)
    (elem : (tc.elem t).isSome = true) (seg : tc.segmented t = false) (inside : j < c)
    (held : (a.at? [Layout.slots, (tc.subscript t).slot d c j]).isSome = true) : j < l := by
  obtain ⟨i, mem, same⟩ := List.mem_map.1 (F.slots _ held)
  have bound := F.bound
  have lt := (mem_offsets.1 mem).2
  simp only [filledEnd, seg, Bool.false_eq_true, ↓reduceIte] at lt bound
  have eq := law.slot_inj t elem d c i j (Nat.lt_of_lt_of_le lt bound) inside same
  omega

end Words

section Lookups

variable {σ : StateSetting} {T : Type} [DecidableEq T] {tc : TypeCells T} {placeTy : σ.Ty → Option T} {ty : σ.Ty}
  {t : T} {a b : Owned} {k : Nat}

/-- The first length admits an offset that has the slot exactly where the second does. -/
theorem LengthEdit.admits_kept (E : LengthEdit tc t a b k) (layout : WindowSteps σ tc placeTy)
    (known : placeTy ty = some t) {z : Int} (slot : σ.slot ty a z = some k) :
    lengthAdmits (a.at? [Layout.len]) z = lengthAdmits (b.at? [Layout.len]) z := by
  obtain ⟨l, l', c, d, A, B, _⟩ := E.facts
  have seg := layout.single ty t a z k known slot
  obtain ⟨_, pos, at_, inside⟩ := layout.physical ty t a z k known slot
  cases win : tc.window t with
  | false =>
    obtain rfl : l = l' := (A.whole seg win).trans (B.whole seg win).symm
    rw [A.len, B.len]
  | true =>
    have lt := inside win l A.words.1
    have bound := A.bound
    simp only [filledEnd, seg, Bool.false_eq_true, ↓reduceIte] at bound
    have lt' := B.offset E.law E.elem seg (Nat.lt_of_lt_of_le lt bound) (by
      rw [at_ d c A.words.2.2 A.words.2.1]
      exact E.held)
    rw [A.admits, B.admits]
    exact decide_eq_decide.2 (by omega)

omit [DecidableEq T] in
private theorem word_in {i n : Nat} (read : a.at? [i] = some (.int 64 false n)) : wordIn a i = some n := by
  unfold wordIn
  rw [read]
  rfl

/-- A page or a segment that the first length gives the slot has it by the second. -/
theorem LengthEdit.selected_kept (E : LengthEdit tc t a b k) (laws : StateLaws σ) {u : σ.Ty}
    (alike : RegionReads.SlotsAlike σ tc (RegionReads.Shaped tc) t ty u) (tag : a.tag? = b.tag?)
    (count : a.partCount = b.partCount) {sel : SRowSelection} {idx : String → Option Int}
    (kind : (∃ x, ∃ z : Nat, sel = .page x ∧ idx x = some (z : Int)) ∨ tc.segmented t = true)
    (others : ∀ word ∈ layoutPaths σ ty a (.group idx sel), word ≠ [Layout.len] → a.at? word = b.at? word)
    {ks ks' : List Nat} (found : σ.rowSlots ty a sel idx = some ks) (later : σ.rowSlots ty b sel idx = some ks')
    (mem : k ∈ ks) : k ∈ ks' := by
  obtain ⟨l, l', c, d, A, B, segs⟩ := E.facts
  by_cases same : l = l'
  · subst same
    have layout : SameLayout σ ty a b (.group idx sel) := laws.layout_stable ty a b _ tag count fun word listed => by
      by_cases len : word = [Layout.len]
      · rw [len, A.len, B.len]
      · exact others word listed len
    obtain rfl := Option.some.inj (found.symm.trans ((group_slots layout).trans later))
    exact mem
  · have seg : tc.segmented t = false := Bool.eq_false_iff.2 fun yes => same (segs yes)
    obtain ⟨x, z, rfl, at_⟩ := kind.resolve_right fun yes => Bool.false_ne_true (seg.symm.trans yes)
    obtain ⟨_, rfl⟩ := alike.page seg a l d c A.shaped (word_in A.len) (word_in A.head) (word_in A.cap) x idx z ks at_ found
    obtain ⟨_, rfl⟩ := alike.page seg b l' d c B.shaped (word_in B.len) (word_in B.head) (word_in B.cap) x idx z ks' at_
      later
    obtain ⟨j, hj, eq⟩ := List.mem_map.1 mem
    obtain ⟨low, high⟩ := mem_offsets.1 hj
    have bound := A.bound
    simp only [filledEnd, seg, Bool.false_eq_true, ↓reduceIte] at bound
    have lt := B.offset E.law E.elem seg (j := j) (by omega) (by rw [eq]; exact E.held)
    exact List.mem_map.2 ⟨j, mem_offsets.2 ⟨low, by omega⟩, eq⟩

end Lookups

end Kernel.DescribeProof.Returns
