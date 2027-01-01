module

public import Whitefoot.Interfaces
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

/-- Resolve a cut and its continuation through the same holder alternative.
Only the written suffix contributes new steps. -/
theorem resolve_occurrence {st : AState Ty} {p : RPlace Ty} {m : Nat} {x : StepR Ty}
    (hx : p.steps[m]? = some x) (nd : x ≠ .deref) {l : Loc Ty} (hl : l ∈ resolve st (p.take m)) :
    ∃ (X : Loc Ty) (rest : List (StepR Ty)) (j : Nat), rest[j]? = some x ∧
      (j + 1 == rest.length) = (m + 1 == p.steps.length) ∧
      l = X.extend (rest.take j) ∧ X.extend rest ∈ resolve st p := by
  obtain ⟨r, steps⟩ := p
  have plain : resolve st ⟨r, steps⟩ = [.path ⟨r, steps⟩] →
      resolve st (RPlace.take ⟨r, steps⟩ m) = [.path (RPlace.take ⟨r, steps⟩ m)] →
      ∃ (X : Loc Ty) (rest : List (StepR Ty)) (j : Nat), rest[j]? = some x ∧
        (j + 1 == rest.length) = (m + 1 == steps.length) ∧
        l = X.extend (rest.take j) ∧ X.extend rest ∈ resolve st ⟨r, steps⟩ := by
    intro whole cut
    rw [cut] at hl
    rw [List.mem_singleton.mp hl]
    exact ⟨.path ⟨r, []⟩, steps, m, hx, rfl, rfl, by rw [whole]; exact List.mem_singleton_self _⟩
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
            exact ⟨X, ss, k, hx', by simp, rfl, by rw [whole]; exact List.mem_map.mpr ⟨X, hX, rfl⟩⟩
        · exact plain (by cases s <;> first | rfl | exact absurd rfl through)
            (by cases s <;> first | rfl | exact absurd rfl through)
  | _ => exact plain rfl rfl

/-- Where a place names a position, each word the position reads is one of the
words of a location the whole place resolves to. -/
theorem resolve_position {st : AState Ty} {p : RPlace Ty} {m : Nat} {x : StepR Ty} (hx : p.steps[m]? = some x)
    (nd : x ≠ .deref) {w : Nat} (hw : w ∈ x.positionWords tc (m + 1 == p.steps.length)) {l : Loc Ty}
    (hl : l ∈ resolve st (p.take m)) : ∃ l' ∈ resolve st p, l.extend [.measure w] ∈ l'.positionReads tc := by
  obtain ⟨X, rest, j, step, last, rfl, mem⟩ := resolve_occurrence hx nd hl
  rw [← last] at hw
  exact ⟨_, mem, position_extend X step hw⟩

theorem mem_handleSteps {s cut : List (StepR Ty)} :
    cut ∈ handleSteps s ↔ ∃ i, s[i]? = some .content ∧ cut = s.take i := by
  constructor
  · intro h
    obtain ⟨i, _, found⟩ := List.mem_filterMap.mp h
    split at found
    · exact ⟨i, by assumption, (Option.some.inj found).symm⟩
    · cases found
  · rintro ⟨i, h, rfl⟩
    refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, ?_⟩
    rw [h]

theorem handle_append (s : List (StepR Ty)) {rest : List (StepR Ty)} {j : Nat}
    (hx : rest[j]? = some .content) : s ++ rest.take j ∈ handleSteps (s ++ rest) := by
  refine mem_handleSteps.mpr ⟨s.length + j, ?_, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact hx
  · rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A read immediately before a written crossing belongs to the resolution
of the operand, including below a captured target. -/
theorem resolve_handle {st : AState Ty} {p : RPlace Ty} {m : Nat} (hx : p.steps[m]? = some .content)
    {l : Loc Ty} (hl : l ∈ resolve st (p.take m)) : ∃ parent ∈ resolve st p, l ∈ parent.handleReads := by
  obtain ⟨X, rest, j, step, _, rfl, mem⟩ := resolve_occurrence hx (by simp) hl
  refine ⟨_, mem, ?_⟩
  cases X with
  | path q => exact List.mem_map.mpr ⟨_, handle_append q.steps step, rfl⟩
  | cover a t suf m => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, handle_append suf step, rfl⟩)

/-- A crossing emitted by resolution identifies the written operand, the
index of its step and the exact prefix read at each alternative. -/
theorem directAccesses_handle {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty}
    {p operand : RPlace Ty} {i : Nat} {sa : SAccess Ty}
    (mem : sa ∈ directAccesses kw c st p) (tag : sa.subject = some (.crossing operand i)) :
    operand = p ∧ p.steps[i]? = some .content ∧ sa.place = some (p.take i) ∧
      sa.locs = resolve st (p.take i) ∧
      ∀ l ∈ sa.locs, ∃ parent ∈ resolve st p, l ∈ parent.handleReads := by
  let ordinary : SAccess Ty → Bool := fun a => match a.subject with
    | some (.crossing ..) => false
    | _ => true
  have sym (j : Sym) : (symRead c.body j).all ordinary = true := by
    unfold symRead
    split <;> rfl
  have key (j : Sym) : (keyAccesses kw c.body st j).all ordinary = true := by
    unfold keyAccesses
    split
    · refine List.all_eq_true.mpr fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        rfl
    · rfl
  have exclude {xs : List (SAccess Ty)} (h : sa ∈ xs) (all : xs.all ordinary = true) : False := by
    have ok := List.all_eq_true.mp all sa h
    simp [ordinary, tag] at ok
  unfold directAccesses resolveWith at mem
  rcases written : writtenSteps c p with ⟨d, below⟩
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · exact (exclude head (by split <;> rfl)).elim
  obtain ⟨n, _, h⟩ := List.mem_flatMap.mp later
  split at h
  · rename_i step
    obtain rfl := List.mem_singleton.mp h
    cases tag
    have hx : p.steps[d + n]? = some .content := by
      have eq := PlaceReads.written_at (c := c) (p := p) n
      rw [written] at eq
      exact eq.trans step
    exact ⟨rfl, hx, rfl, rfl, fun _ hl => resolve_handle hx hl⟩
  all_goals
    refine (exclude h ?_).elim
    first
      | exact key _
      | rfl
      | (split <;> rfl)
      | (simp only [List.all_append, sym, Bool.true_and] <;> first | rfl | split <;> rfl)

/-- Of the reads that resolve a place, each of a descriptor word but `len` is
at a word a position of a location the place resolves to reads. -/
theorem resolveAccesses_position {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}
    (mem : sa ∈ directAccesses kw c st p) {q : RPlace Ty} {w : Nat} (word : sa.place = some (q.extend [.measure w]))
    (other : w ≠ Layout.len) (descriptor : ∀ i, sa.subject ≠ some (.crossing p i)) :
    ∀ l ∈ sa.locs, ∃ l' ∈ resolve st p, l ∈ l'.positionReads c.tc := by
  unfold directAccesses resolveWith at mem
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
      | content =>
        simp only [hs, List.mem_singleton] at inside
        subst sa
        exact (descriptor (d + n) rfl).elim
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

/-- A cut through a handle includes that handle among its resolution
reads. An earlier cut is also a cut of the handle path. Below a mapped
target, cutting the anchor keeps the same anchor prefix. -/
theorem handle_reads_cut {l w : Loc Ty} (h : l ∈ w.handleReads) (n : Nat) :
    w.known.take n = l.known.take n ∨
      ∃ p, l = .path p ∧ l ∈ (Loc.path (w.known.take n)).handleReads := by
  have whereAt : l.known = w.known ∨
      ∃ k, w.known.steps[k]? = some .content ∧ l = .path (w.known.take k) := by
    cases w with
    | path p =>
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨k, hx, rfl⟩ := mem_handleSteps.mp hs
      exact .inr ⟨k, hx, rfl⟩
    | cover a t suf m =>
      rcases List.mem_append.mp h with h | h
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
        obtain ⟨k, hx, rfl⟩ := mem_handleSteps.mp hs
        exact .inr ⟨k, hx, rfl⟩
      · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
        exact .inl rfl
  rcases whereAt with same | ⟨k, hx, rfl⟩
  · exact .inl (by rw [same])
  by_cases le : n ≤ k
  · left
    change w.known.take n = (w.known.take k).take n
    simp only [RPlace.take, List.take_take, Nat.min_eq_left le]
  · refine .inr ⟨_, rfl, List.mem_map.mpr ⟨w.known.steps.take k,
      mem_handleSteps.mpr ⟨k, ?_, ?_⟩, rfl⟩⟩
    · show (w.known.steps.take n)[k]? = some .content
      rw [List.getElem?_take_of_lt (by omega)]
      exact hx
    · show _ = (w.known.steps.take n).take k
      rw [List.take_take, Nat.min_eq_left (by omega)]

end ViewsProof
end Kernel
