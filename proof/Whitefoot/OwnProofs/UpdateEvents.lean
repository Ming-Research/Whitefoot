module

public import Whitefoot.OwnProofs.TakenPlaces

/-!
# The accesses of an in-place update go on (part L4)

An in-place update takes the old value out of its target, or reads it where its
type has copy, and then evaluates its other arguments. No access writes.

Where the target is read, a later argument is as an operand after others is.
Where it is consumed, a later argument is resolved in a store that lacks the
value taken. The judgment keeps each other argument's place apart from the
target (`target_apart`), and what is not under the target is still there
(`TakenPlaces`), so the argument's accesses go on (`taken_goes`). None of them
overlaps the place taken (`taken_left`). The bytes of a
map's key in an argument are not compared with the target as its place is. The
judgment refuses a key read through a reference the take ends
(`laterArgumentRejections`), so the target is not at or above them
(`key_outlives`).
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-- A place is what precedes one of its steps, then that step and the rest. -/
theorem cut_whole {Ty : Type} {q : RPlace Ty} {m : Nat} {a : StepR Ty} (at_ : q.steps[m]? = some a) :
    (q.take m).extend (a :: q.steps.drop (m + 1)) = q := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  obtain ⟨r, steps⟩ := q
  simp only at lt eq
  subst eq
  simp only [RPlace.take, RPlace.extend]
  rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]

/-! ## The bytes of a key -/

section Bytes
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty}

/-- The read of a byte of a key the place `p` names is at the locations of the
reference that key is read through, and of an element it selects. What the
element holds, if anything, is a byte. -/
theorem byte_place (mem : sa ∈ directAccesses kw c a p) (byte : KeyByte sa) {val : Valuation} {entry s : Store}
    {rt : Root → Option Ty} {act : ActId} {prior : List RowEvent} {acc : Access}
    (held : accessHeld c val entry s rt act prior acc sa = true) :
    ∃ k b es, KeyRef c p k ∧ sa.locs = resolve a (keyPlace k) ∧
      RowEdit.fresh c val entry s rt act (boundSoFar act prior) (keyPlace k) = some (.elems b es) ∧ acc.place ∈ es ∧
        ∀ v, s.get? acc.place = some (.owned v) → (Prelude.KeySet.byte (some v)).isSome = true := by
  obtain ⟨k₀, i₀, n₀, hk⟩ := byte
  have sym : ∀ i, sa ∈ symRead (Ty := Ty) c.body i → False := by
    intro i h
    unfold symRead at h
    split at h
    · rw [List.mem_singleton.mp h] at hk
      cases hk
    · cases h
  have word : ∀ (ls : List (Loc Ty)) (q : RPlace Ty) (w : Nat), sa = wordRead ls q w → False := by
    intro ls q w eq
    rw [eq] at hk
    cases hk
  have words : ∀ (q : Prop) [Decidable q] (ls : List (Loc Ty)) (r : RPlace Ty) (u v : Nat),
      sa ∈ (if q then [wordRead ls r u, wordRead ls r v] else []) → False := by
    intro q _ ls r u v h
    split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h <;> exact word _ _ _ h
    · cases h
  unfold directAccesses resolveWith at mem
  rcases written : writtenSteps c p with ⟨m, below⟩
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · exfalso
    split at head
    · rw [List.mem_singleton.mp head] at hk
      cases hk
    · rw [List.mem_singleton.mp head] at hk
      cases hk
    · cases head
  · obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp later
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some e =>
      cases e with
      | index t i =>
        simp only [hs, List.mem_append] at inside
        exact (inside.elim (sym i) (words _ _ _ _ _)).elim
      | range t lo hi =>
        simp only [hs, List.mem_append] at inside
        exact (inside.elim (fun h => h.elim (sym lo) (sym hi)) (words _ _ _ _ _)).elim
      | page t i =>
        simp only [hs, List.mem_append, List.mem_singleton] at inside
        exact (inside.elim (fun h => h.elim (sym i) (word _ _ _)) (words _ _ _ _ _)).elim
      | segment t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact (sym i h).elim
        · split at h
          · exact (word _ _ _ (List.mem_singleton.mp h)).elim
          · cases h
      | segAll t =>
        simp only [hs] at inside
        split at inside
        · exact (word _ _ _ (List.mem_singleton.mp inside)).elim
        · cases inside
      | key i =>
        simp only [hs, keyAccesses, Body.keyVar?, List.nil_append] at inside
        cases found : c.body.syms.find? (·.1 == i) with
        | none => simp [found] at inside
        | some y =>
          simp only [found, Option.map_some, List.mem_cons] at inside
          rcases inside with h | h
          · rw [h] at hk
            cases hk
          · obtain ⟨_, _, eq⟩ := List.mem_map.mp h
            have locs := congrArg SAccess.locs eq.symm
            rw [← eq] at held
            obtain ⟨_, _, ref, fresh, _, mem⟩ := key_there (p := p) (by rw [written]; exact List.mem_of_getElem? hs)
              (by simp [Body.keyVar?, found]) held
            refine ⟨_, _, _, ref, locs, fresh, mem, fun v get => ?_⟩
            simp only [accessHeld, Option.all_some] at held
            unfold keyHeld KeyRead.selection at held
            dsimp only [KeyRead.operand?, Option.bind_some] at held
            simp only [fresh] at held
            obtain ⟨w, _, held⟩ := any_witness held
            have value := (Bool.and_eq_true_iff.mp held).2
            simp only [get] at value
            rw [beq_iff_eq.mp value]
            rfl
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact (word _ _ _ h).elim
      | _ => simp [hs] at inside

end Bytes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held} {p : RPlace Ty} {f : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}

/-- After a consumed target, the access that consumed it is the first after its
resolution. The store is as the boundary had it but for the target's place and
the bindings the arguments since took. -/
theorem target_emptied (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d.context (d.after pre) p]) ++
      (l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) :
    ∃ (row : Row P) (s : Store) (acc : List RowEvent)
      (_ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) (a : Access),
      (RowEvent.accesses d.events)[(nodeAccesses d.widths d.context d.input pre).length +
        (resolveAccesses d.widths d.context (d.after pre) p).length]? = some a ∧
      (∀ R, s.root? R = I.s₁.root? R) ∧
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a
        ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ = true ∧
      accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act acc a
        ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ = true ∧
      (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length +
        (resolveAccesses d.widths d.context (d.after pre) p).length ∧
      Nonempty (Emptied I (l.flatMap (takes d.context)) a.place) := by
  obtain ⟨⟨_, J, _⟩, _, struck, _⟩ := argument_state I.judged hx hq d.widths
  have plain : ∀ y ∈ l.flatMap (takes d.context), d.b.isRef y = false := fun y hy => J.operands.plain hy
  have ok := RowShares.update_checked (d.clean I.split)
  have readyp := FirstEvent.access ok
  have namedp := I.typed.2 p List.mem_cons_self
  have target : targetAccess d.context (d.after pre) p = ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ := by
    simp only [targetAccess, take, ↓reduceIte]
  have shape : accs d pre (.update p f args ws) = resolveAccesses d.widths d.context (d.after pre) p ++
      ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ ::
        args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) := by
    rw [← target]
    exact List.append_assoc _ [targetAccess d.context (d.after pre) p] _
  have memp : (⟨.consume, resolve (d.after pre) p, true, some p, none⟩ : SAccess Ty) ∈
      accs d pre (.update p f args ws) := by rw [shape]; simp
  have quiet : ∀ s ∈ resolveAccesses d.widths d.context (d.after pre) p, s.kind = .read :=
    fun s hs => resolveAccesses_read hs
  have size : left.length = (resolveAccesses d.widths d.context (d.after pre) p).length + 1 +
      (l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left').length := by
    rw [before, List.length_append (as := _ ++ [_]), List.length_append (bs := [_])]
    rfl
  exact emptied_at I (gone := l.flatMap (takes d.context))
    shape quiet (by omega) plain (fun i s low high index nonread => by
      obtain ⟨n, rfl⟩ : ∃ n, i = (nodeAccesses d.widths d.context d.input pre).length + n :=
        ⟨i - (nodeAccesses d.widths d.context d.input pre).length, by omega⟩
      have small : n < (accs d pre (.update p f args ws)).length := by
        rw [eq, List.length_append]
        omega
      rw [node_at I.split small, eq, List.getElem?_append_left (by omega), before, List.getElem?_append_right (by
        rw [List.length_append, List.length_singleton]
        omega)] at index
      rcases List.mem_append.mp (List.mem_of_getElem? index) with hs | hs
      · exact (struck s hs nonread).2
      · exact absurd (reads s hs) nonread) (fun path a size _ matched held =>
      ((bare_usable (I.recut path) shape size quiet readyp (no_part ok) namedp).itself ((I.recut path).under memp)
        matched held (by simp)).2.1)

/-- After a consumed target, the boundary's store is as it was but for the
target's place and the bindings the arguments since took. The access that
consumed the target is the first after its resolution, and its place does not
overlap that of an argument's access. -/
theorem taken_left (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d.context (d.after pre) p]) ++
      (l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q)
    (at_ : sa ∈ resolveAccesses d.widths d.context (d.after pre) q ∨
      ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve (d.after pre) q, false, some q, none⟩)
    (T : Tries d acc value sa) :
    ∃ b a, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [a.place] q ∧
      (∀ u ∈ q.innerPlaces d.b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [a.place] u) ∧
      (RowEvent.accesses d.events)[(nodeAccesses d.widths d.context d.input pre).length +
        (resolveAccesses d.widths d.context (d.after pre) p).length]? = some a ∧ a.place.overlaps acc.place = false := by
  obtain ⟨⟨b, J, inner⟩, parts, _, free⟩ := argument_state I.judged hx hq d.widths
  have O := J.operands
  have ok := RowShares.update_checked (d.clean I.split)
  have readyp := FirstEvent.access ok
  have namedp := I.typed.2 p List.mem_cons_self
  have validp : ∀ y, holderOf d.context p = some y → FirstEvent.Valid (d.after pre).holders y := readyp.1
  have target : targetAccess d.context (d.after pre) p = ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ := by
    simp only [targetAccess, take, ↓reduceIte]
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  have shape : accs d pre (.update p f args ws) = resolveAccesses d.widths d.context (d.after pre) p ++
      ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ ::
        args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) := by
    rw [← target]
    exact List.append_assoc _ [targetAccess d.context (d.after pre) p] _
  have memp : (⟨.consume, resolve (d.after pre) p, true, some p, none⟩ : SAccess Ty) ∈
      accs d pre (.update p f args ws) := by rw [shape]; simp
  obtain ⟨row₂, s₂, acc₂, path₂, a, made, same, matched₂, held₂, _, ⟨E⟩⟩ :=
    target_emptied I take eq count hx before reads hq
  obtain ⟨_, l₂, hl₂, conc₂⟩ := RowOwners.match_loc matched₂ rfl
  simp only [accessHeld] at held₂
  split at held₂
  case h_2 => cases held₂
  rename_i y fresh₂
  have hT : a.place ∈ y.places := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held₂).1).1
  have reach : Reaches I p y := reaches_of_fresh (I.recut path₂) same namedp.root validp fresh₂
  have cap : ∀ u ∈ q :: q.innerPlaces d.b, ∀ z, Captured d.context u z → a.place.root ≠ .binding d.f.act z :=
    fun u hu z hz root => free take u hu z hz l₂ hl₂ ((RowKept.root_known l₂).trans
      (matched_root (d := d.cut I.path₁) (u := s₂) (I.under memp l₂ hl₂) conc₂ root))
  have usable : ∀ u ∈ q :: q.innerPlaces d.b,
      Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [a.place] u := by
    intro u hu
    obtain ⟨V, clean⟩ : Judges d.context (d.after pre) b (l.flatMap (takes d.context)) u ∧ namesPart u = false := by
      rcases List.mem_cons.mp hu with rfl | h
      · exact ⟨J, parts⟩
      · exact inner u h
    exact ⟨O, fun z hz => (O.dead z hz).2, E.carries, V.ready, V.keys, V.named, clean, fun z hz =>
      ⟨(V.captured z hz).1, (V.captured z hz).2, fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact Bool.eq_false_iff.mpr fun c => cap u hu z hz (ov_covers_iff.mp c).1.symm⟩⟩
  refine ⟨b, a, usable q List.mem_cons_self, fun u hu => usable u (.tail _ hu), made, ?_⟩
  have names : Names d.widths d.context (d.after pre) q sa :=
    at_.elim .resolves fun ⟨kind, nw, eq⟩ => .itself kind false nw eq
  obtain ⟨u, hu, direct, selected⟩ := names.source
  have U := usable u hu
  have valid : ∀ y, holderOf d.context u = some y → FirstEvent.Valid (d.after pre).holders y :=
    fun y hy => U.valid y (.inl hy)
  have apart : sa.place ≠ none ∨ DirectByte sa → ∀ t ∈ resolve (d.after pre) p, ∀ r ∈ resolve (d.after pre) u,
      overlapsLoc d.context.tc d.context.proves t r = false := by
    intro place
    rcases selected rfl place with eq | src
    · subst u
      exact target_apart I.judged take (by rw [hx]; simp) hq
    · exact inner_apart I.judged take (by rw [hx]; simp) hq src
  obtain ⟨_, m, hm, conc⟩ := RowOwners.match_loc T.matched (by
    rcases direct with ⟨res⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact OffWord.resolve sa (OffsetReads.direct res)
    · rfl
    · rfl)
  rcases direct with ⟨res⟩ | ⟨slot, range, rfl⟩ | ⟨kind, mark, nw, rfl⟩
  · by_cases byte : KeyByte sa
    · obtain ⟨k, _, _, ref, locs, fresh, within, holds⟩ := byte_place res byte T.held
      have validk : ∀ y, holderOf d.context (keyPlace k) = some y → FirstEvent.Valid (d.after pre).holders y := by
        intro y hy
        obtain rfl := Option.some.inj (ref.holder.symm.trans hy)
        exact U.valid k (.inr ref)
      have typed : KeyTyped d.context k := by
        obtain ⟨i, step, var, _⟩ := ref
        exact U.named.keyed i (written_sub step) k var
      have off := E.off (U.key_placed ref (locs ▸ hm)) (I.under mem m hm) conc
      exact E.byte_beside holds off (E.prefix_beside reach hT validp (.inl ⟨k, rfl⟩) validk
        (key_outlives I.judged take (by rw [hx]; simp) hq hu ref typed) fresh within fun cover => off (ov_covers_iff.mp cover).1)
    have off := E.off (U.operands.reads_placed I.good U.dead U.ready U.no_state U.named.direct
      (fun z hz => (U.captured z hz).2.1) res byte hm) (I.under mem m hm) conc
    rcases resolve_reads res byte with ⟨z, locs, _, why⟩ | ⟨n, w, s, rfl, index, slot, through⟩
    · have whole := at_binding T.matched locs
      rw [whole]
      refine ov_overlaps_of_root ?_
      rcases why with holder | hz | state
      · exact E.not_ref (RowOperands.holder_some holder).1
      · exact cap u hu z hz
      · exact (U.no_state z state).elim
    · refine E.word_beside reach hT validp (b := u.take n) U.named.root (fun z hz => valid z ?_) slot
        (extra := u.steps.drop (n + 1)) ?_ T.held off
      · rw [← through, FirstEvent.holder_extend _ _ _ (by simp)]
        exact hz
      · rw [cut_whole index]
        exact apart (.inl (by simp [wordRead]))
  · obtain ⟨_, _, fresh, within, _⟩ := direct_fresh (c := d.context) slot T.held
    exact E.place_beside reach hT validp U.named.root valid (apart (.inr ⟨_, _, rfl⟩)) fresh within
      (E.off (U.located hm (direct_plain slot T.held)) (I.under mem m hm) conc)
  · have held := T.held
    simp only [accessHeld] at held
    split at held
    · rename_i sel fresh
      exact E.place_beside reach hT validp U.named.root valid (apart (.inl (by simp))) fresh
        (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1)
        (E.off (U.located hm (Usable.plain T.held)) (I.under mem m hm) conc)
    · cases held

/-- An access of an argument after a consumed target goes on. -/
theorem taken_goes (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d.context (d.after pre) p]) ++
      (l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q)
    (at_ : sa ∈ resolveAccesses d.widths d.context (d.after pre) q ∨
      ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve (d.after pre) q, false, some q, none⟩)
    (T : Tries d acc value sa) : GoesOn d acc := by
  obtain ⟨b, a, U, inner, _, apart⟩ := taken_left I take eq count hx before reads hq at_ T
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  have only : ∀ g ∈ [a.place], g.covers acc.place = false := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact (Bool.or_eq_false_iff.mp apart).1
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · exact U.resolves res mem T only inner
  · exact U.takes nw mem T only

/-- After a target that was read, the boundary's store is as it was but for the
bindings the arguments since took. -/
theorem read_left (I : Inside d pre post (.update p f args ws)) (take : ¬ targetConsumed d.context p = true)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d.context (d.after pre) p]) ++
      (l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) :
    ∃ b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [] q ∧
      InnerJudges d.context (d.after pre) b (l.flatMap (takes d.context)) q := by
  obtain ⟨⟨b, J, inner⟩, parts, struck, _⟩ := argument_state I.judged hx hq d.widths
  have O := J.operands
  have plain : ∀ y ∈ l.flatMap (takes d.context), d.b.isRef y = false := fun y hy => O.plain hy
  have le : (RowEvent.accesses I.acc₁).length ≤ (RowEvent.accesses d.events).length := by
    have : (RowEvent.accesses d.events).length = _ := count
    rw [this, I.count₁]
    exact Nat.le_add_right _ _
  have roots := roots_since (gone := l.flatMap (takes d.context)) (N := d.made) I.path₁
    (fun i s low high index nonread => by
      have hs := I.since eq count low high index
      rw [before] at hs
      rcases List.mem_append.mp hs with hs | hs
      · rcases List.mem_append.mp hs with hs | hs
        · exact absurd (resolveAccesses_read hs) nonread
        · rw [List.mem_singleton.mp hs] at nonread
          exact absurd (by simp [take]) nonread
      · rcases List.mem_append.mp hs with hs | hs
        · exact (struck s hs nonread).2
        · exact absurd (reads s hs) nonread) d.path le (Nat.le_refl _)
  exact ⟨b, ⟨O, fun z hz => (O.dead z hz).2, .of_roots plain (d.acts.trans (d.cut I.path₁).acts.symm) roots, J.ready, J.keys, J.named,
    parts, fun z hz => ⟨(J.captured z hz).1, (J.captured z hz).2, by simp⟩⟩, inner⟩

/-- An access of an update before an argument's, but for reads, is its target's
or one of the arguments' before. -/
theorem update_index (I : Inside d pre post (.update p f args ws))
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right) {l : List (Arg Ty)} {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d.context (d.after pre) p]) ++
      (l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {i : Nat} {s : SAccess Ty}
    (low : (nodeAccesses d.widths d.context d.input pre).length ≤ i)
    (high : i < (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (at_ : (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s) (nonread : s.kind ≠ .read) :
    (i = (nodeAccesses d.widths d.context d.input pre).length +
        (resolveAccesses d.widths d.context (d.after pre) p).length ∧ s = targetAccess d.context (d.after pre) p) ∨
      s ∈ l.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = (nodeAccesses d.widths d.context d.input pre).length + n :=
    ⟨i - (nodeAccesses d.widths d.context d.input pre).length, by omega⟩
  have small : n < left.length := by omega
  rw [node_at I.split (by rw [eq, List.length_append]; omega), eq, List.getElem?_append_left small, before,
    List.append_assoc] at at_
  rcases Nat.lt_trichotomy n (resolveAccesses d.widths d.context (d.after pre) p).length with lt | rfl | gt
  · rw [List.getElem?_append_left lt] at at_
    exact absurd (resolveAccesses_read (List.mem_of_getElem? at_)) nonread
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at at_
    exact .inl ⟨rfl, (Option.some.inj at_).symm⟩
  · obtain ⟨m, eq⟩ : ∃ m, n - (resolveAccesses d.widths d.context (d.after pre) p).length = m + 1 :=
      ⟨n - (resolveAccesses d.widths d.context (d.after pre) p).length - 1, by omega⟩
    rw [List.getElem?_append_right (Nat.le_of_lt gt), eq, List.singleton_append, List.getElem?_cons_succ] at at_
    rcases List.mem_append.mp (List.mem_of_getElem? at_) with hs | hs
    · exact .inr hs
    · exact absurd (reads s hs) nonread

/-- Each access of an update goes on. -/
theorem update_goes (I : Inside d pre post (.update p f args ws))
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa) :
    GoesOn d acc := by
  have ok := RowShares.update_checked (d.clean I.split)
  have whole : resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d.context (d.after pre) p ::
      args.flatMap (RowOperands.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right := by
    rw [← eq]
    exact (List.append_assoc _ [targetAccess d.context (d.after pre) p] _).symm
  rcases take_split (FirstEvent.access ok) (no_part ok) (I.typed.2 p List.mem_cons_self) (l₀ := [])
    (by split <;> simp) rfl (by simp) whole (T.handles I eq count) with go | ⟨l₁, before₁, rest⟩
  · exact go
  obtain ⟨l, x, r, left', q, hx, before, reads, hq, at_⟩ := argument_split before₁ rest
  by_cases take : targetConsumed d.context p = true
  · exact taken_goes I take eq count hx before reads hq at_ T
  obtain ⟨b, U, inner⟩ := read_left I take eq count hx before reads hq
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · exact U.resolves res mem T (by simp) (U.nested inner)
  · exact U.takes nw mem T (by simp)

end EventCut
end Kernel
