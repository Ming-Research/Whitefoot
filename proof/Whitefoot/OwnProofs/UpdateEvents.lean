import Whitefoot.OwnProofs.TakenPlaces

/-!
# The accesses of an in-place update go on (part L4)

An in-place update takes the old value out of its target, or reads it where its
type has copy, and then evaluates its other arguments. No access writes.

Where the target is read, a later argument is as an operand after others is.
Where it is consumed, a later argument is resolved in a store that lacks the
value taken. The judgment keeps each other argument's place apart from the
target (`target_apart`), and what is not under the target is still there
(`TakenPlaces`), so the argument's accesses go on (`taken_goes`). The bytes of a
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
  obtain ⟨row₂, s₂, acc₂, path₂, a, same, matched₂, held₂, ⟨E⟩⟩ := emptied_at I (gone := l.flatMap (takes d.context))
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
  have cap : ∀ z, Captured d.context q z → a.place.covers (Place.binding d.f.act z) = false := by
    intro z hz
    refine Bool.eq_false_iff.mpr fun c => (captured z hz).2.2 take l₂ hl₂ ?_
    exact (RowKept.root_known l₂).trans (matched_root (d := d.cut I.path₁) (u := s₂) (I.under memp l₂ hl₂) conc₂
      (ov_covers_iff.mp c).1.symm)
  have U : Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [a.place] q :=
    ⟨O, fun z hz => (O.dead z hz).2, E.carries, ready, keys, named, parts, fun z hz => ⟨(captured z hz).1, (captured z hz).2.1,
      fun g hg => by
        rw [List.mem_singleton.mp hg]
        exact cap z hz⟩⟩
  have valid : ∀ y, holderOf d.context q = some y → FirstEvent.Valid (d.after pre).holders y :=
    fun y hy => U.valid y (.inl hy)
  have apart := target_apart I take (by rw [hx]; simp) hq
  have only : a.place.covers acc.place = false → ∀ g ∈ [a.place], g.covers acc.place = false := by
    intro no g hg
    rw [List.mem_singleton.mp hg]
    exact no
  obtain ⟨_, m, hm, conc⟩ := RowOwners.match_loc T.matched
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · have agree : ∀ (o : RPlace Ty) r, r.isFrozen = false → d.written o r = d.R.rootTy d.st.frames d.store r :=
      fun _ _ nf => RowEdit.writtenTy_of nf
    have bytes : ∀ k z, KeyRef d.context q k → RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store
        (d.written (keyPlace k)) d.f.act (boundSoFar d.f.act d.events) (keyPlace k) = some z →
        acc.place ∈ z.places → sa.locs = resolve (d.after pre) (keyPlace k) → a.place.covers acc.place = false := by
      intro k z ref fresh within locs
      have validk : ∀ y, holderOf d.context (keyPlace k) = some y → FirstEvent.Valid (d.after pre).holders y := by
        intro y hy
        obtain rfl := Option.some.inj (ref.holder.symm.trans hy)
        exact U.valid k (.inr ref)
      exact E.prefix_beside reach hT validp (.inl ⟨k, rfl⟩) validk (key_outlives I take (by rw [hx]; simp) hq ref)
        (agree (keyPlace k)) fresh
        within fun cover => E.off (U.key_placed ref (locs ▸ hm)) (I.under mem m hm) conc cover
    refine U.resolves res mem T (fun byte => only ?_) fun k z ref fresh within locs =>
      only (bytes k z ref fresh within locs)
    have off := fun cover => E.off (U.operands.reads_placed I.good U.dead U.ready U.no_state U.named.direct
      (fun z hz => (captured z hz).2.1) res byte hm) (I.under mem m hm) conc cover
    rcases resolve_reads res byte with ⟨z, locs, why⟩ | ⟨n, w, s, rfl, index, slot, through⟩
    · have whole := at_binding T.matched locs
      rw [whole]
      rcases why with holder | hz | state
      · exact Bool.eq_false_iff.mpr fun c => E.not_ref (RowTail.holder_some holder).1 (ov_covers_iff.mp c).1.symm
      · exact cap z hz
      · exact (U.no_state z state).elim
    · refine E.word_beside reach hT validp (b := q.take n) named.root (fun z hz => valid z ?_) slot
        (extra := q.steps.drop (n + 1)) ?_ T.held off
      · rw [← through, FirstEvent.holder_extend _ _ _ (by simp)]
        exact hz
      · rw [cut_whole index]
        exact apart
  · refine U.takes nw mem T (only ?_)
    have held := T.held
    simp only [accessHeld] at held
    split at held
    · rename_i sel fresh
      exact E.place_beside reach hT validp named.root valid apart (fun _ nf => RowEdit.writtenTy_of nf) fresh
        (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1).1)
        fun cover => E.off (U.located hm (Usable.plain T.held)) (I.under mem m hm) conc cover
    · cases held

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
  obtain ⟨l, x, r, left', right', hx, one, len⟩ := flatMap_at _ args l₁.length sa (by
    rw [rest, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl)
  have before₂ : l₁ = l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left' := by
    have whole := rest
    rw [hx, List.flatMap_append, List.flatMap_cons, one, List.append_assoc, ← List.append_assoc] at whole
    exact (List.append_inj_left whole (by rw [List.length_append]; omega)).symm
  have before : left = (resolveAccesses d.widths d.context (d.after pre) p ++ [targetAccess d pre p]) ++
      (l.flatMap (RowTail.argAccesses d.widths d.context (d.after pre)) ++ left') := by
    rw [← before₂, List.append_assoc]
    exact before₁
  obtain ⟨reads, q, hq, at_⟩ := operand_access one
  by_cases take : targetConsumed d.context p = true
  · exact taken_goes I take eq count hx before reads hq at_ T
  -- the target was read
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
  have U : Usable I b (l.flatMap (takes d.context)) (l.flatMap (takes d.context)) [] q :=
    ⟨O, fun z hz => (O.dead z hz).2, .of_roots plain (d.acts.trans (d.cut I.path₁).acts.symm) roots, ready, keys, named,
      parts, fun z hz => ⟨(captured z hz).1, (captured z hz).2.1, by simp⟩⟩
  have mem : sa ∈ accs d pre (.update p f args ws) := by rw [eq]; simp
  rcases at_ with res | ⟨kind, nw, rfl⟩
  · exact U.resolves res mem T (fun _ => by simp) (by simp)
  · exact U.takes nw mem T (by simp)

end EventCut
end Kernel
