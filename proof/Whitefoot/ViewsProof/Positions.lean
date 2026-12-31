module

public import Whitefoot.Interfaces
public import Whitefoot.OwnProofs.PlaceReads
public import Whitefoot.OwnProofs.KeyOrigins
public import Whitefoot.OwnProofs.RowOperands

/-!
# The words the positions of a location read

`Loc.positionReads` lists the descriptor words that say which places a
location selects. Resolving a place reads each of them but a `len`
(`resolveAccesses_position`), and the words of a location are those of a path
cut short, or lie under it (`reads_cut`).
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {Ty : Type} {tc : TypeCells Ty}

theorem mem_positionSteps {s s' : List (StepR Ty)} :
    s' ∈ positionSteps tc s ↔ ∃ (k : Nat) (x : StepR Ty) (w : Nat), s[k]? = some x ∧
      w ∈ x.positionWords tc (k + 1 == s.length) ∧ s' = s.take k ++ [.measure w] := by
  unfold positionSteps
  constructor
  · intro h
    obtain ⟨k, _, h⟩ := List.mem_flatMap.mp h
    cases hx : s[k]? with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact ⟨k, x, w, hx, hw, rfl⟩
  · rintro ⟨k, x, w, hx, hw, rfl⟩
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hx
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr lt, ?_⟩
    simp only [hx]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩

/-- A step reads the same words wherever it stands, but for a length, which
reads one as the last step only. -/
theorem words_last {x : StepR Ty} {w : Nat} {a b : Bool} (h : w ∈ x.positionWords tc a) (last : a = true → b = true) :
    w ∈ x.positionWords tc b := by
  cases x with
  | measure v =>
    cases a with
    | false => simp [StepR.positionWords] at h
    | true => rw [last rfl]; exact h
  | _ => exact h

/-- The words a step reads after some others are read where those are appended
to more. -/
theorem position_append (s : List (StepR Ty)) {rest : List (StepR Ty)} {j : Nat} {x : StepR Ty} {w : Nat}
    (hx : rest[j]? = some x) (hw : w ∈ x.positionWords tc (j + 1 == rest.length)) :
    s ++ rest.take j ++ [.measure w] ∈ positionSteps tc (s ++ rest) := by
  refine mem_positionSteps.mpr ⟨s.length + j, x, w, ?_, words_last hw fun last => ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hx
  · have last := beq_iff_eq.mp last
    rw [List.length_append]
    exact beq_iff_eq.mpr (by omega)
  · rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem position_extend (X : Loc Ty) {rest : List (StepR Ty)} {j : Nat} {x : StepR Ty} {w : Nat}
    (hx : rest[j]? = some x) (hw : w ∈ x.positionWords tc (j + 1 == rest.length)) :
    (X.extend (rest.take j)).extend [.measure w] ∈ (X.extend rest).positionReads tc := by
  cases X with
  | path q => exact List.mem_map.mpr ⟨_, position_append q.steps hx hw, rfl⟩
  | cover a t suf m =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, position_append suf hx hw, rfl⟩)

/-- Where a place names a position, each word the position reads is one of the
words of a location the whole place resolves to. -/
theorem resolve_position {st : AState Ty} {p : RPlace Ty} {m : Nat} {x : StepR Ty} (hx : p.steps[m]? = some x)
    (nd : x ≠ .deref) {w : Nat} (hw : w ∈ x.positionWords tc (m + 1 == p.steps.length)) {l : Loc Ty}
    (hl : l ∈ resolve st (p.take m)) : ∃ l' ∈ resolve st p, l.extend [.measure w] ∈ l'.positionReads tc := by
  obtain ⟨r, steps⟩ := p
  have plain : resolve st ⟨r, steps⟩ = [.path ⟨r, steps⟩] →
      resolve st (RPlace.take ⟨r, steps⟩ m) = [.path (RPlace.take ⟨r, steps⟩ m)] →
      ∃ l' ∈ resolve st ⟨r, steps⟩, l.extend [.measure w] ∈ l'.positionReads tc := by
    intro whole cut
    rw [cut] at hl
    rw [List.mem_singleton.mp hl]
    refine ⟨.path ⟨r, steps⟩, by rw [whole]; exact List.mem_singleton_self _, ?_⟩
    exact position_extend (.path ⟨r, []⟩) (rest := steps) (j := m) hx hw
  cases r with
  | binding y =>
    cases steps with
    | nil => simp at hx
    | cons s ss =>
      cases m with
      | zero =>
        have same : s = x := by simpa using hx
        rw [← same] at nd
        exact plain (by cases s <;> first | rfl | exact absurd rfl nd) rfl
      | succ k =>
        by_cases through : s = .deref
        · subst through
          have hx' : ss[k]? = some x := by simpa using hx
          have hw' : w ∈ x.positionWords tc (k + 1 == ss.length) := words_last hw fun last => by
            have last := beq_iff_eq.mp last
            simp only [List.length_cons] at last
            exact beq_iff_eq.mpr (by omega)
          cases found : st.holders.find? (·.name == y) with
          | none =>
            exact plain (by simp only [resolve, found]) (by simp only [RPlace.take, List.take_succ_cons, resolve, found])
          | some h =>
            have cut : resolve st (RPlace.take ⟨.binding y, .deref :: ss⟩ (k + 1)) =
                h.targets.map (·.extend (ss.take k)) := by
              simp only [RPlace.take, List.take_succ_cons, resolve, found]
            have whole : resolve st ⟨.binding y, .deref :: ss⟩ = h.targets.map (·.extend ss) := by
              simp only [resolve, found]
            rw [cut] at hl
            obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hl
            exact ⟨X.extend ss, by rw [whole]; exact List.mem_map.mpr ⟨X, hX, rfl⟩, position_extend X hx' hw'⟩
        · exact plain (by cases s <;> first | rfl | exact absurd rfl through)
            (by cases s <;> first | rfl | exact absurd rfl through)
  | _ => exact plain rfl rfl

/-- Of the reads that resolve a place, each of a descriptor word but `len` is
at a word a position of a location the place resolves to reads. -/
theorem resolveAccesses_position {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}
    (mem : sa ∈ resolveWithKeys (keyAccesses kw c.body st) c st p) {q : RPlace Ty} {w : Nat} (word : sa.place = some (q.extend [.measure w]))
    (other : w ≠ Layout.len) : ∀ l ∈ sa.locs, ∃ l' ∈ resolve st p, l ∈ l'.positionReads c.tc := by
  unfold resolveWithKeys at mem
  rcases written : writtenSteps c p with ⟨d, below⟩
  have cut : d = (writtenSteps c p).1 := by rw [written]
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · split at head
    · rw [List.mem_singleton.mp head] at word
      simp at word
    · rw [List.mem_singleton.mp head] at word
      simp at word
    · cases head
  · obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp later
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some e =>
      have at' : p.steps[d + n]? = some e := by rw [cut, PlaceReads.written_at, written]; exact hs
      -- a captured value's read is of a whole binding
      have sym : ∀ i, sa ∈ symRead (Ty := Ty) c.body i → False := by
        intro i h
        unfold symRead at h
        split at h
        · rw [List.mem_singleton.mp h] at word
          simp at word
        · cases h
      have one : ∀ v, sa = wordRead (resolve st (p.take (d + n))) (p.take (d + n)) v → v = w := by
        rintro v rfl
        have eq := congrArg RPlace.steps (Option.some.inj word)
        have last := congrArg List.getLast? eq
        simpa [RPlace.extend] using last
      have read : e ≠ .deref → ∀ v, sa = wordRead (resolve st (p.take (d + n))) (p.take (d + n)) v →
          v ∈ e.positionWords c.tc (d + n + 1 == p.steps.length) →
          ∀ l ∈ sa.locs, ∃ l' ∈ resolve st p, l ∈ l'.positionReads c.tc := by
        rintro nd v rfl hv l hl
        obtain ⟨l₀, h₀, rfl⟩ := List.mem_map.mp hl
        exact resolve_position at' nd hv h₀
      have length : ∀ v, v = Layout.len → sa = wordRead (resolve st (p.take (d + n))) (p.take (d + n)) v → False :=
        fun v isLen eq => other ((one v eq).symm.trans isLen)
      have words : ∀ (one' reads : Bool), e ≠ .deref →
          (reads = true → ∀ v, v = Layout.head ∨ v = Layout.cap → v ∈ e.positionWords c.tc (d + n + 1 == p.steps.length)) →
          sa ∈ (if one' && reads then [wordRead (resolve st (p.take (d + n))) (p.take (d + n)) Layout.head,
            wordRead (resolve st (p.take (d + n))) (p.take (d + n)) Layout.cap] else []) →
          ∀ l ∈ sa.locs, ∃ l' ∈ resolve st p, l ∈ l'.positionReads c.tc := by
        intro one' reads nd both h
        split at h
        · rename_i on
          have on := (Bool.and_eq_true_iff.mp on).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h
          · exact read nd _ h (both on _ (.inl rfl))
          · exact read nd _ h (both on _ (.inr rfl))
        · cases h
      cases e with
      | index t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact (sym i h).elim
        · refine words _ _ (by simp) (fun on v hv => ?_) h
          rcases hv with rfl | rfl <;> simp [StepR.positionWords, on]
      | range t lo hi =>
        simp only [hs, List.mem_append] at inside
        rcases inside with (h | h) | h
        · exact (sym lo h).elim
        · exact (sym hi h).elim
        · refine words _ _ (by simp) (fun on v hv => ?_) h
          rcases hv with rfl | rfl <;> simp [StepR.positionWords, on]
      | page t i =>
        simp only [hs, List.mem_append, List.mem_singleton] at inside
        rcases inside with (h | h) | h
        · exact (sym i h).elim
        · exact (length _ rfl h).elim
        · refine words _ _ (by simp) (fun on v hv => ?_) h
          rcases hv with rfl | rfl <;> simp [StepR.positionWords, on]
      | segment t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact (sym i h).elim
        · split at h
          · exact read (by simp) _ (List.mem_singleton.mp h) (by simp [StepR.positionWords])
          · cases h
      | segAll t =>
        simp only [hs] at inside
        split at inside
        · exact read (by simp) _ (List.mem_singleton.mp inside) (by simp [StepR.positionWords])
        · cases inside
      | key i =>
        simp only [hs, keyAccesses, Body.keyVar?] at inside
        cases found : c.body.syms.find? (·.1 == i) with
        | none => simp [found] at inside
        | some y =>
          simp only [found, Option.map_some, List.mem_cons] at inside
          rcases inside with h | h
          · rw [h] at word
            simp at word
          · obtain ⟨m, _, eq⟩ := List.mem_map.mp h
            rw [← eq] at word
            simp at word
      | part t v =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h
        · exact (length _ rfl h).elim
        · exact read (by simp) _ h (by simp [StepR.positionWords])
        · exact read (by simp) _ h (by simp [StepR.positionWords])
      | _ => simp [hs] at inside

/-! ## The words of a location and its cuts -/

/-- A word of a location has its known prefix, or stands where a step of that
prefix reads it. -/
theorem positionReads_known {l w : Loc Ty} (h : l ∈ w.positionReads tc) :
    l.known = w.known ∨ ∃ (k : Nat) (x : StepR Ty) (d : Nat), w.known.steps[k]? = some x ∧
      d ∈ x.positionWords tc (k + 1 == w.known.steps.length) ∧
      l = .path { w.known with steps := w.known.steps.take k ++ [.measure d] } := by
  cases w with
  | path p =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    obtain ⟨k, x, d, hx, hd, rfl⟩ := mem_positionSteps.mp hs
    exact .inr ⟨k, x, d, hx, hd, rfl⟩
  | cover a t suf m =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, x, d, hx, hd, rfl⟩ := mem_positionSteps.mp hs
      exact .inr ⟨k, x, d, hx, hd, rfl⟩
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact .inl rfl

/-- A place cut before a word appended to a longer cut of it. -/
theorem take_word (p : RPlace Ty) {i k : Nat} (le : k ≤ i) (len : i ≤ p.steps.length) (s : List (StepR Ty)) :
    p.take k = ({ p with steps := p.steps.take i ++ s } : RPlace Ty).take k := by
  show RPlace.mk p.root (p.steps.take k) = RPlace.mk p.root ((p.steps.take i ++ s).take k)
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_eq_left le]

/-- A word of a location lies under a cut of the location, or is a word of the
cut. -/
theorem reads_cut {l w : Loc Ty} (h : l ∈ w.positionReads tc) (n : Nat) :
    (∃ j, w.known.take n = l.known.take j) ∨
      ∃ p, l = .path p ∧ l ∈ (Loc.path (w.known.take n)).positionReads tc := by
  rcases positionReads_known h with same | ⟨k, x, d, hx, hd, rfl⟩
  · exact .inl ⟨n, by rw [same]⟩
  · obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hx
    by_cases le : n ≤ k
    · exact .inl ⟨n, take_word w.known le (Nat.le_of_lt lt) _⟩
    · refine .inr ⟨_, rfl, List.mem_map.mpr ⟨w.known.steps.take k ++ [.measure d],
        mem_positionSteps.mpr ⟨k, x, d, ?_, words_last hd fun last => ?_, ?_⟩, rfl⟩⟩
      · show (w.known.steps.take n)[k]? = some x
        rw [List.getElem?_take_of_lt (by omega)]
        exact hx
      · have last := beq_iff_eq.mp last
        show (k + 1 == (w.known.steps.take n).length) = true
        rw [List.length_take]
        exact beq_iff_eq.mpr (by omega)
      · show _ = (w.known.steps.take n).take k ++ _
        rw [List.take_take, Nat.min_eq_left (by omega)]

end ViewsProof
end Kernel

namespace Kernel.ViewsProof

/-- A descriptor in the expanded resolution comes from a position of
the outer place or of one of its captured operands. -/
theorem origin_position {Ty : Type} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty}
    {p q : RPlace Ty} {sa : SAccess Ty} {w : Nat}
    (mem : sa ∈ resolveWithKeys (originAccesses kw c st) c st p)
    (word : sa.place = some (q.extend [.measure w])) (other : w ≠ Layout.len) :
    ∃ base, (base = p ∨ ∃ i, (i, base) ∈ c.body.directKeys) ∧
      ∀ l ∈ sa.locs, ∃ parent ∈ resolve st base, l ∈ parent.positionReads c.tc := by
  rcases origin_resolution_cases mem with outer | ⟨i, base, captured, inner | ⟨_, _, rfl⟩⟩
  · exact ⟨p, .inl rfl, resolveAccesses_position outer word other⟩
  · exact ⟨base, .inr ⟨i, captured⟩, resolveAccesses_position inner word other⟩
  · cases word

-- Count positions in the concatenated list, even if a preceding operand
-- contributes no accesses or the same descriptor is read twice.
theorem origin_position_at {T : Type} {kw : ReadWidths} {c : Ctx T} {st : AState T} {ps : List (RPlace T)}
    {a : SAccess T} {k w : Nat} {q : RPlace T}
    (atIndex : (ps.flatMap (resolveWithKeys (originAccesses kw c st) c st))[k]? = some a)
    (word : a.place = some (q.extend [.measure w])) (other : w ≠ Layout.len) :
    ∃ p ∈ ps, ∃ base, (base = p ∨ ∃ i, (i, base) ∈ c.body.directKeys) ∧
      ∀ l ∈ a.locs, ∃ parent ∈ resolve st base, l ∈ parent.positionReads c.tc := by
  obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atIndex)
  exact ⟨p, hp, ViewsProof.origin_position mem word other⟩

end Kernel.ViewsProof

namespace Kernel.ViewsProof
/-- A descriptor in a resolution is either an explicit
offset value or a position read of the operand supplying it. -/
theorem resolveInputs_position {T : Type} {kw : ReadWidths} {c : Ctx T}
    {st : AState T} {p : RPlace T} {a : SAccess T} {w : Nat} {q : RPlace T}
    (mem : a ∈ resolveInputs kw c st p)
    (word : a.place = some (q.extend [.measure w])) (other : w ≠ Layout.len) :
    ∃ r, (r = p ∨ r ∈ computedInputs c.body c.body.inlineOffsets p) ∧
      (a ∈ valueRead kw c st r ∨
        ∃ base, (base = r ∨ ∃ i, (i,base) ∈ c.body.directKeys) ∧
          ∀ l ∈ a.locs, ∃ parent ∈ resolve st base, l ∈ parent.positionReads c.tc) := by
  rcases resolveInputs_cases mem with h | ⟨r,hr,h | h⟩
  · exact ⟨p,.inl rfl,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inl h⟩

end Kernel.ViewsProof
