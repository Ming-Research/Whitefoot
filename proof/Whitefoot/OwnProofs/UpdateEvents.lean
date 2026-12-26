import Whitefoot.OwnProofs.TakenPlaces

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
theorem byte_place (mem : sa ∈ resolveAccesses kw c a p) (byte : KeyByte sa) {val : Valuation} {entry s : Store}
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
  unfold resolveAccesses at mem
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
        simp only [hs, keyAccesses, Body.keyVar?] at inside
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
            unfold keyHeld at held
            dsimp only at held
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

/-- The access of an update's target. -/
abbrev targetAccess (d : RowPart C P Ty) (pre : List (Ev Ty)) (p : RPlace Ty) : SAccess Ty :=
  ⟨if targetConsumed d.context p then .consume else .read, resolve (d.after pre) p,
    targetConsumed d.context p, some p, none⟩

/-- The accesses of an update. -/
theorem update_accesses (kw : ReadWidths) (k : Nat) : evAccesses kw d.context (d.after pre) k (.update p f args ws) =
    (resolveAccesses kw d.context (d.after pre) p ++ [targetAccess d pre p]) ++
      args.flatMap (RowTail.argAccesses kw d.context (d.after pre)) := rfl

/-- The judgment keeps a consumed target apart from each other argument's
place. -/
theorem target_apart (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    {x : Arg Ty} (hx : x ∈ args) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) :
    ∀ l ∈ resolve (d.after pre) p, ∀ r ∈ resolve (d.after pre) q, overlapsLoc d.R.tc d.context.proves l r = false := by
  intro l hl r hr
  have mem : ∃ m, (m, q) ∈ ((Ev.update p f args ws).argPlaces d.context).tail := by
    cases x with
    | ref q' =>
      obtain rfl := Option.some.inj hq
      refine ⟨false, ?_⟩
      simp only [Ev.argPlaces, List.tail_cons, List.mem_filterMap]
      exact ⟨_, hx, rfl⟩
    | own u =>
      cases u with
      | lit v => cases hq
      | use q' s =>
        obtain rfl := Option.some.inj hq
        refine ⟨s == .move, ?_⟩
        simp only [Ev.argPlaces, List.tail_cons, List.mem_filterMap]
        exact ⟨_, hx, rfl⟩
  obtain ⟨m, mem⟩ := mem
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_tail] at at_
  have zero : ((Ev.update p f args ws).argPlaces d.context)[0]? = some (true, p) := by
    simp [Ev.argPlaces, take]
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have h := args_apart I
  unfold argumentsApart at h
  have all := (Bool.and_eq_true_iff.mp h).1
  have one := List.all_eq_true.mp (List.all_eq_true.mp all 0 (List.mem_range.mpr (by
    rw [List.length_map]
    omega))) (j + 1) (List.mem_range.mpr (by
    rw [List.length_map]
    exact lt))
  simp only [List.getElem?_map, zero, at_, Option.map_some] at one
  have one := (Bool.or_eq_true_iff.mp one).resolve_left (by simp)
  have here := List.all_eq_true.mp (List.all_eq_true.mp one l hl) r hr
  refine Bool.eq_false_iff.mpr fun yes => ?_
  have yes : overlapsLoc d.context.tc d.context.proves l r = true := yes
  simp [yes] at here

/-- A reference a key of an argument is read through is valid before the update,
and a consumed target is not at or above one of its locations. -/
theorem key_outlives (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    {x : Arg Ty} (hx : x ∈ args) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) {k : String}
    (ref : KeyRef d.context q k) : ∀ l ∈ resolve (d.after pre) p, ∀ r ∈ resolve (d.after pre) (keyPlace k),
      mayPrefixOrSelf d.R.tc d.context.proves l r = false := by
  have later : laterArgumentRejections d.context (d.after pre) (.update p f args ws) = [] :=
    laterArguments_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state) I.split
  simp only [laterArgumentRejections, take, ↓reduceIte] at later
  obtain ⟨g, found, valid⟩ := args_keys later x hx q hq k ref
  obtain ⟨before, apart⟩ := RowEditAccess.takes_survive _ _ _ _ _ g found valid
  intro l hl r hr
  simp only [keyPlace, resolve, before] at hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  have kept := apart l hl t ht
  have same : t.extend [] = t := by cases t <;> simp [Loc.extend, RPlace.extend]
  rw [← same] at kept
  exact kept

/-- The judgment names the place of each other argument of an update, rejects
none of them, and roots each in a binding or a constant. -/
theorem update_judged (I : Inside d pre post (.update p f args ws)) :
    (∀ y ∈ args, ∀ w, FirstEvent.argPlace y = some w → w ∈ (Ev.update p f args ws).places) ∧
      (RowEditEvents.argsFrom d.context args (d.after pre) []).2 = [] ∧ ∀ y ∈ args, Rooted y := by
  have places : ∀ y ∈ args, ∀ w, FirstEvent.argPlace y = some w → w ∈ (Ev.update p f args ws).places := by
    intro y hy w hw
    refine List.mem_append_right (p :: ws) (List.mem_filterMap.mpr ⟨y, hy, ?_⟩)
    cases y with
    | ref q => exact hw
    | own l =>
      cases l with
      | lit v => cases hw
      | use q m => exact hw
  have clean : (RowEditEvents.argsFrom d.context args (d.after pre) []).2 = [] := by
    have h := (RowEditEvents.update_shape _ _ _ _ _ _ (d.clean I.split)).1
    simp only [callStep] at h
    exact (List.append_eq_nil_iff.mp h).1
  have rooted : ∀ y ∈ args, Rooted y := by
    rintro y hy w m rfl z hz
    rcases (I.typed.2 w (places _ hy w rfl)).root with ⟨v, hv⟩ | ⟨v, hv⟩ <;> rw [hv] at hz <;> cases hz
  exact ⟨places, clean, rooted⟩

/-- The state that judges an argument after the target and the arguments `l`,
and what it says of the argument's place. -/
theorem argument_state (I : Inside d pre post (.update p f args ws)) {l r : List (Arg Ty)} {x : Arg Ty}
    (hx : args = l ++ x :: r) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) :
    ∃ b, Operands d.context (d.after pre) b (l.flatMap (takes d.context)) ∧ FirstEvent.Ready d.context b q ∧
      (∀ y, KeyRef d.context q y → FirstEvent.Valid b.holders y) ∧ namesPart q = false ∧ Named d.context (d.after pre) q ∧
      (∀ s ∈ l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)), s.kind ≠ .read →
        ∃ y ∈ l.flatMap (takes d.context), Strikes s y) ∧
      (∀ y ∈ l.flatMap (takes d.context), d.b.isRef y = false) ∧
      ∀ y, Captured d.context q y → (d.after pre).readable y = true ∧ y ∉ l.flatMap (takes d.context) ∧
        (targetConsumed d.context p = true → ∀ m ∈ resolve (d.after pre) p, m.root ≠ .binding y) := by
  obtain ⟨places, clean, rooted⟩ := update_judged I
  have mem : q ∈ (Ev.update p f args ws).places := places x (by rw [hx]; simp) q hq
  have within : ∀ y ∈ l, y ∈ args := fun y hy => by rw [hx]; exact List.mem_append_left _ hy
  rw [hx] at clean
  obtain ⟨b, O, accepted, owns⟩ :=
    operands_at l (.start I.inv I.good.liveNodup) (fun y hy => rooted y (within y hy)) clean
  rw [List.nil_append] at O
  obtain ⟨ready, parts⟩ := operand_ready accepted hq
  have named := I.typed.2 q mem
  refine ⟨b, O, ready, operand_keys accepted hq, parts, named, fun s hs nonread => ?_, fun y hy => ?_, fun y cap => ⟨?_, fun taken => ?_,
    fun take m hm root => ?_⟩⟩
  · obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨z, taken, strikes⟩ := operand_strikes hs nonread (owns y hy)
    exact ⟨z, List.mem_flatMap.mpr ⟨y, hy, taken⟩, strikes⟩
  · obtain ⟨t, decl⟩ := own_decl (O.dead y hy).1
    have decl : d.b.decl? y = some (t, .own) := decl
    simp [Body.isRef, decl]
  · obtain ⟨s, hs, i, hi, z, found, rfl⟩ := cap
    exact named.syms s hs i hi z found
  · obtain ⟨sb, sits, consumes, strikes⟩ := taken_access (kw := oneRead) (a := d.after pre) taken
    refine I.captured (A := (resolveAccesses oneRead d.context (d.after pre) p ++ [targetAccess d pre p]) ++
      l.flatMap (RowTail.argAccesses oneRead d.context (d.after pre)))
      (B := (x :: r).flatMap (RowTail.argAccesses oneRead d.context (d.after pre))) ?_ mem (fun sb hsb =>
        List.mem_flatMap.mpr ⟨x, List.mem_cons_self, argument_reads hq hsb⟩) (List.mem_append_right _ sits) consumes
      strikes.hit cap
    rw [update_accesses, hx, List.flatMap_append, ← List.append_assoc]
  · refine I.captured (A := resolveAccesses oneRead d.context (d.after pre) p ++ [targetAccess d pre p])
      (B := args.flatMap (RowTail.argAccesses oneRead d.context (d.after pre))) (update_accesses oneRead 0) mem
      (fun sb hsb => List.mem_flatMap.mpr ⟨x, by rw [hx]; simp, argument_reads hq hsb⟩)
      (List.mem_append_right _ (List.mem_singleton_self _)) (by simp [take]) (List.any_eq_true.mpr ⟨m, hm, ?_⟩) cap
    simp [root]

/-- After a consumed target, the boundary's store is as it was but for the
target's place and the bindings the arguments since took. The access that
consumed the target is the first after its resolution, and its place does not
overlap that of an argument's access. -/
theorem taken_left (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d pre p]) ++
      (l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q)
    (at_ : sa ∈ resolveAccesses d.widths d.context (d.after pre) q ∨
      ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve (d.after pre) q, false, some q, none⟩)
    (T : Tries d acc value sa) :
    ∃ b a, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [a.place] q ∧
      (RowEvent.accesses d.events)[(nodeAccesses d.widths d.context d.input pre).length +
        (resolveAccesses d.widths d.context (d.after pre) p).length]? = some a ∧ a.place.overlaps acc.place = false := by
  obtain ⟨b, O, ready, keys, parts, named, struck, plain, captured⟩ := argument_state I hx hq
  have ok := RowShares.update_checked (d.clean I.split)
  have readyp := FirstEvent.access ok
  have namedp := I.typed.2 p List.mem_cons_self
  have validp : ∀ y, holderOf d.context p = some y → FirstEvent.Valid (d.after pre).holders y := readyp.1
  have target : targetAccess d pre p = ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ := by
    simp only [targetAccess, take, ↓reduceIte]
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  have shape : accs d pre (.update p f args ws) = resolveAccesses d.widths d.context (d.after pre) p ++
      ⟨.consume, resolve (d.after pre) p, true, some p, none⟩ ::
        args.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) := by
    rw [← target]
    exact List.append_assoc _ [targetAccess d pre p] _
  have memp : (⟨.consume, resolve (d.after pre) p, true, some p, none⟩ : SAccess Ty) ∈
      accs d pre (.update p f args ws) := by rw [shape]; simp
  have quiet : ∀ s ∈ resolveAccesses d.widths d.context (d.after pre) p, s.kind = .read :=
    fun s hs => resolveAccesses_read hs
  have size : left.length = (resolveAccesses d.widths d.context (d.after pre) p).length + 1 +
      (l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left').length := by
    rw [before, List.length_append (as := _ ++ [_]), List.length_append (bs := [_])]
    rfl
  -- the store the target was taken from
  obtain ⟨row₂, s₂, acc₂, path₂, a, made, same, matched₂, held₂, ⟨E⟩⟩ := emptied_at I (gone := l.flatMap (takes d.context))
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
      · exact struck s hs nonread
      · exact absurd (reads s hs) nonread) (fun path a size _ matched held =>
      ((bare_usable (I.recut path) shape size quiet readyp (no_part ok) namedp).itself ((I.recut path).under memp)
        matched held (by simp)).2.1)
  obtain ⟨_, l₂, hl₂, conc₂⟩ := RowOwners.match_loc matched₂
  simp only [accessHeld] at held₂
  split at held₂
  case h_2 => cases held₂
  rename_i y fresh₂
  have hT : a.place ∈ y.places := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held₂).1).1
  have reach : Reaches I p y := reaches_of_fresh (I.recut path₂) same namedp.root validp fresh₂
  have cap : ∀ z, Captured d.context q z → a.place.root ≠ .binding d.f.act z := fun z hz root =>
    (captured z hz).2.2 take l₂ hl₂ ((RowKept.root_known l₂).trans
      (matched_root (d := d.cut I.path₁) (u := s₂) (I.under memp l₂ hl₂) conc₂ root))
  have U : Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [a.place] q :=
    ⟨O, fun z hz => (O.dead z hz).2, E.carries, ready, keys, named, parts, fun z hz => ⟨(captured z hz).1, (captured z hz).2.1,
      fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact Bool.eq_false_iff.mpr fun c => cap z hz (ov_covers_iff.mp c).1.symm⟩⟩
  have valid : ∀ y, holderOf d.context q = some y → FirstEvent.Valid (d.after pre).holders y :=
    fun y hy => U.valid y (.inl hy)
  have apart := target_apart I take (by rw [hx]; simp) hq
  refine ⟨b, a, U, made, ?_⟩
  obtain ⟨_, m, hm, conc⟩ := RowOwners.match_loc T.matched
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · by_cases byte : KeyByte sa
    · obtain ⟨k, _, _, ref, locs, fresh, within, holds⟩ := byte_place res byte T.held
      have validk : ∀ y, holderOf d.context (keyPlace k) = some y → FirstEvent.Valid (d.after pre).holders y := by
        intro y hy
        obtain rfl := Option.some.inj (ref.holder.symm.trans hy)
        exact U.valid k (.inr ref)
      have off := E.off (U.key_placed ref (locs ▸ hm)) (I.under mem m hm) conc
      exact E.byte_beside holds off (E.prefix_beside reach hT validp (.inl ⟨k, rfl⟩) validk
        (key_outlives I take (by rw [hx]; simp) hq ref) fresh within fun cover => off (ov_covers_iff.mp cover).1)
    have off := E.off (U.operands.reads_placed I.good U.dead U.ready U.no_state U.named.direct
      (fun z hz => (captured z hz).2.1) res byte hm) (I.under mem m hm) conc
    rcases resolve_reads res byte with ⟨z, locs, why⟩ | ⟨n, w, s, rfl, index, slot, through⟩
    · have whole := at_binding T.matched locs
      rw [whole]
      refine ov_overlaps_of_root ?_
      rcases why with holder | hz | state
      · exact E.not_ref (RowTail.holder_some holder).1
      · exact cap z hz
      · exact (U.no_state z state).elim
    · refine E.word_beside reach hT validp (b := q.take n) named.root (fun z hz => valid z ?_) slot
        (extra := q.steps.drop (n + 1)) ?_ T.held off
      · rw [← through, FirstEvent.holder_extend _ _ _ (by simp)]
        exact hz
      · rw [cut_whole index]
        exact apart
  · have held := T.held
    simp only [accessHeld] at held
    split at held
    · rename_i sel fresh
      exact E.place_beside reach hT validp named.root valid apart fresh
        (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1)
        (E.off (U.located hm (Usable.plain T.held)) (I.under mem m hm) conc)
    · cases held

/-- An access of an argument after a consumed target goes on. -/
theorem taken_goes (I : Inside d pre post (.update p f args ws)) (take : targetConsumed d.context p = true)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d pre p]) ++
      (l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q)
    (at_ : sa ∈ resolveAccesses d.widths d.context (d.after pre) q ∨
      ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve (d.after pre) q, false, some q, none⟩)
    (T : Tries d acc value sa) : GoesOn d acc := by
  obtain ⟨b, a, U, _, apart⟩ := taken_left I take eq count hx before reads hq at_ T
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  have only : ∀ g ∈ [a.place], g.covers acc.place = false := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact (Bool.or_eq_false_iff.mp apart).1
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · exact U.resolves res mem T (fun _ => only) fun _ _ _ _ _ _ => only
  · exact U.takes nw mem T only

/-- After a target that was read, the boundary's store is as it was but for the
bindings the arguments since took. -/
theorem read_left (I : Inside d pre post (.update p f args ws)) (take : ¬ targetConsumed d.context p = true)
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) {l r : List (Arg Ty)}
    {x : Arg Ty} (hx : args = l ++ x :: r) {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d pre p]) ++
      (l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {q : RPlace Ty} (hq : FirstEvent.argPlace x = some q) :
    ∃ b, Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [] q := by
  obtain ⟨b, O, ready, keys, parts, named, struck, plain, captured⟩ := argument_state I hx hq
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
        · exact struck s hs nonread
        · exact absurd (reads s hs) nonread) d.path le (Nat.le_refl _)
  exact ⟨b, O, fun z hz => (O.dead z hz).2, .of_roots plain (d.acts.trans (d.cut I.path₁).acts.symm) roots, ready, keys, named,
      parts, fun z hz => ⟨(captured z hz).1, (captured z hz).2.1, by simp⟩⟩

/-- The argument that makes an access after the target's, and the accesses made
before it. -/
theorem argument_split {l₁ : List (SAccess Ty)}
    (before₁ : left = resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d pre p :: l₁)
    (rest : args.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) = l₁ ++ sa :: right) :
    ∃ l x r left' q, args = l ++ x :: r ∧
      left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d pre p]) ++
        (l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left') ∧
      (∀ s ∈ left', s.kind = .read) ∧ FirstEvent.argPlace x = some q ∧
        (sa ∈ resolveAccesses d.widths d.context (d.after pre) q ∨
          ∃ kind, kind ≠ .write ∧ sa = ⟨kind, resolve (d.after pre) q, false, some q, none⟩) := by
  obtain ⟨l, x, r, left', right', hx, one, len⟩ := flatMap_at _ args l₁.length sa (by
    rw [rest, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl)
  have before₂ : l₁ = l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left' := by
    have whole := rest
    rw [hx, List.flatMap_append, List.flatMap_cons, one, List.append_assoc, ← List.append_assoc] at whole
    exact (List.append_inj_left whole (by rw [List.length_append]; omega)).symm
  obtain ⟨reads, q, hq, at_⟩ := operand_access one
  refine ⟨l, x, r, left', q, hx, ?_, reads, hq, at_⟩
  rw [← before₂, List.append_assoc]
  exact before₁

/-- An access of an update before an argument's, but for reads, is its target's
or one of the arguments' before. -/
theorem update_index (I : Inside d pre post (.update p f args ws))
    (eq : accs d pre (.update p f args ws) = left ++ sa :: right) {l : List (Arg Ty)} {left' : List (SAccess Ty)}
    (before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d pre p]) ++
      (l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left'))
    (reads : ∀ s ∈ left', s.kind = .read) {i : Nat} {s : SAccess Ty}
    (low : (nodeAccesses d.widths d.context d.input pre).length ≤ i)
    (high : i < (nodeAccesses d.widths d.context d.input pre).length + left.length)
    (at_ : (nodeAccesses d.widths d.context d.input d.node.evs)[i]? = some s) (nonread : s.kind ≠ .read) :
    (i = (nodeAccesses d.widths d.context d.input pre).length +
        (resolveAccesses d.widths d.context (d.after pre) p).length ∧ s = targetAccess d pre p) ∨
      s ∈ l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) := by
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
  have whole : resolveAccesses d.widths d.context (d.after pre) p ++ targetAccess d pre p ::
      args.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) = left ++ sa :: right := by
    rw [← eq]
    exact (List.append_assoc _ [targetAccess d pre p] _).symm
  rcases take_split I (FirstEvent.access ok) (no_part ok) (I.typed.2 p List.mem_cons_self) (l₀ := [])
    (by split <;> simp) rfl (by simp) whole eq count T with go | ⟨l₁, before₁, rest⟩
  · exact go
  obtain ⟨l, x, r, left', q, hx, before, reads, hq, at_⟩ := argument_split before₁ rest
  by_cases take : targetConsumed d.context p = true
  · exact taken_goes I take eq count hx before reads hq at_ T
  obtain ⟨b, U⟩ := read_left I take eq count hx before reads hq
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · exact U.resolves res mem T (fun _ => by simp) (by simp)
  · exact U.takes nw mem T (by simp)

end EventCut
end Kernel
