module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Whitefoot.DescribeProof.Expressions.Conditions
public import Whitefoot.StateProof.Edges

/-!
# The run a row forms and the run the state selects (part L8, #2200)

A row forms a run from its base and its endpoints (`RunMade`), and the act that forms it
in the state takes what the selector gives in the store. They are one run: of the
storage at a place (`selects_slots`, `made_slots`), whose slots are the offsets
[TYPE-12], and of a run, among its elements (`part_of_run`, `made_part`). What a run
holds are values of its element type, at places apart (`captured_slots`,
`captured_part`).

Where the row stops for an operation's reason the forming act is at an undefined site
(`reversed_site`, `over_site`), and the acts before it are what the walk says
(`forming_stops`).

That a value a run is formed of has the words of a storage is the law `range_words`.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-! ## The storage at a place -/

theorem word_of {s : Store} {b : Place} {w : Owned} (stored : s.get? b = some (.owned w)) {i n : Nat}
    (word : w.at? [i] = some (.int 64 false n)) : wordAt s b i = some n := by
  unfold wordAt
  rw [ov_get_below stored, word]
  rfl

/-- The storage at a place, whose typed value has its words. -/
theorem descriptor_of {s : Store} {b : Place} {w : Owned} (stored : s.get? b = some (.owned w)) {n h c : Nat}
    (len : w.at? [Layout.len] = some (.int 64 false n)) (head : w.at? [Layout.head] = some (.int 64 false h))
    (cap : w.at? [Layout.cap] = some (.int 64 false c)) : descriptor s b = some (n, h, c) := by
  unfold descriptor
  rw [word_of stored len, word_of stored head, word_of stored cap]

/-- The slots of a type a run is formed of are its offsets. -/
theorem slots_are_offsets (laws : StateLaws σ) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {ty : σ.Ty}
    (kind : tc.rangeKind ty ≠ none) (b : Place) (h c : Nat) (offs : List Nat) :
    slotPlaces (tc.subscript ty) b h c offs = offs.map fun j => b.below [Layout.slots, j] := by
  unfold slotPlaces
  refine List.map_congr_left fun j _ => ?_
  rw [((laws.run_slots tc ty cells).2 kind).2 h c j]
  rfl

theorem offsetIn_of {get : String → Option Held} {x : String} {z : Int} (value : get x = some (.owned (.int 64 false z)))
    (least : 0 ≤ z) : offsetIn get x = some z.toNat := by
  unfold offsetIn
  rw [value]
  exact ite_eq_left least

/-- What an interval selects of the storage at a place, whose length admits it. -/
theorem selects_slots (laws : StateLaws σ) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc)
    {s : Store} {b : Place} {ty el : σ.Ty} {w : Owned} {mode : RangeMode} (kind : tc.rangeKind ty = some mode)
    (element : σ.element ty = some el) (stored : s.get? b = some (.owned w)) (typed : σ.typed w ty = true)
    {get : String → Option Held} {lo hi : String} {l u : Int} (lower : get lo = some (.owned (.int 64 false l)))
    (upper : get hi = some (.owned (.int 64 false u))) (least : 0 ≤ l) (order : l ≤ u)
    (within : ∀ n, σ.measure ty "len" w = some n → u ≤ n) (keys : List Place) :
    selectionAt tc s b ty get (.interval mode lo hi none) keys =
      some (.range (b.run.advance l.toNat) ((offsets l.toNat u.toNat).map fun j => b.below [Layout.slots, j]) keys) := by
  have some_ : tc.rangeKind ty ≠ none := by rw [kind]; exact fun e => by cases e
  obtain ⟨_, n, h, c, len, head, cap, measure⟩ := laws.range_words tc ty el w cells some_ element typed
  have most := within _ measure
  have ordered : l.toNat ≤ u.toNat ∧ u.toNat ≤ n := by omega
  have picks : selectorPlaces tc s b ty get (.interval mode lo hi none) =
      some (.elems (b.run.advance l.toNat) ((offsets l.toNat u.toNat).map fun j => b.below [Layout.slots, j])) := by
    have source : intervalSource tc s b ty get mode none = some (Sel.one b, n) := by
      have same : (tc.rangeKind ty == some mode) = true := by rw [kind]; exact beq_self_eq_true _
      unfold intervalSource
      rw [descriptor_of stored len head cap]
      show (guard ((tc.rangeKind ty == some mode) = true) : Option Unit).bind (fun _ => some (Sel.one b, n)) = _
      rw [show (guard ((tc.rangeKind ty == some mode) = true) : Option Unit) = some () from ite_eq_left same]
      rfl
    have step : selStep tc (fun i => if i == 0 then l.toNat else u.toNat) s (.one b) (.range ty 0 1) =
        some (.elems (b.run.advance l.toNat) (slotPlaces (tc.subscript ty) b h c (offsets l.toNat u.toNat))) := by
      show (descriptor s b).map _ = _
      rw [descriptor_of stored len head cap]
      rfl
    show (offsetIn get lo).bind (fun l' => (offsetIn get hi).bind fun h' =>
      (intervalSource tc s b ty get mode none).bind fun src =>
        (guard (l' ≤ h' ∧ h' ≤ src.2) : Option Unit).bind fun _ =>
          selStep tc (fun i => if i == 0 then l' else h') s src.1 (.range ty 0 1)) = _
    rw [offsetIn_of lower least, offsetIn_of upper (Int.le_trans least order), source]
    show (guard (l.toNat ≤ u.toNat ∧ u.toNat ≤ n) : Option Unit).bind (fun _ =>
      selStep tc (fun i => if i == 0 then l.toNat else u.toNat) s (.one b) (.range ty 0 1)) = _
    rw [show (guard (l.toNat ≤ u.toNat ∧ u.toNat ≤ n) : Option Unit) = some () from ite_eq_left ordered,
      step, slots_are_offsets laws cells some_]
    rfl
  unfold selectionAt
  rw [picks]

/-- The run the row forms of a reference to a storage is the one the interval selects. -/
theorem made_slots (laws : StateLaws σ) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc) {ty : σ.Ty}
    (kind : tc.rangeKind ty ≠ none) {s : Store} {z u : Int} {b : Place} {keys : List Place} {run : Held}
    (made : RunMade (some (tc.subscript ty)) s z u (.ref b keys) run) :
    run = .range (b.run.advance z.toNat) ((offsets z.toNat u.toNat).map fun j => b.below [Layout.slots, j]) keys := by
  obtain ⟨_, h, c, same, _, _, rfl⟩ := made
  cases same
  rw [slots_are_offsets laws cells kind]

theorem slots_apart (b : Place) {i j : Nat} (ne : i ≠ j) :
    (b.below [Layout.slots, i]).overlaps (b.below [Layout.slots, j]) = false := by
  refine ov_overlaps_false fun _ => ⟨fun pre => ?_, fun pre => ?_⟩
  · have pre : b.path ++ [Layout.slots, i] <+: b.path ++ [Layout.slots, j] := pre
    have pre := (List.prefix_append_right_inj _).1 pre
    exact ne (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 pre).2).1
  · have pre : b.path ++ [Layout.slots, j] <+: b.path ++ [Layout.slots, i] := pre
    have pre := (List.prefix_append_right_inj _).1 pre
    exact ne (List.cons_prefix_cons.1 (List.cons_prefix_cons.1 pre).2).1.symm

theorem slots_list_apart (b : Place) : ∀ {offs : List Nat}, offs.Nodup →
    placesApart (offs.map fun j => b.below [Layout.slots, j]) = true
  | [], _ => rfl
  | j :: offs, once => by
    obtain ⟨new, rest⟩ := List.nodup_cons.1 once
    show ((offs.map fun j => b.below [Layout.slots, j]).all (fun q => !(b.below [Layout.slots, j]).overlaps q) &&
      placesApart (offs.map fun j => b.below [Layout.slots, j])) = true
    refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun q inside => ?_, slots_list_apart b rest⟩
    obtain ⟨i, mem, rfl⟩ := List.mem_map.1 inside
    show (!(b.below [Layout.slots, j]).overlaps (b.below [Layout.slots, i])) = true
    rw [slots_apart b (fun e : j = i => new (by rw [e]; exact mem))]
    rfl

theorem offsets_nodup (l u : Nat) : (offsets l u).Nodup := by
  unfold offsets List.Nodup
  have once : (List.range (u - l)).Pairwise (· ≠ ·) := List.nodup_range
  exact List.pairwise_map.2 (once.imp fun {i j} (ne : i ≠ j) (e : i + l = j + l) => ne (Nat.add_right_cancel e))

/-- Each slot below the length of a typed storage holds a value of its element type. -/
theorem slot_value (laws : StateLaws σ) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc)
    {ty el : σ.Ty} {w : Owned} (kind : tc.rangeKind ty ≠ none)
    (element : σ.element ty = some el) (typed : σ.typed w ty = true) {n : Int}
    (len : σ.measure ty "len" w = some n) {j : Nat} (below : (j : Int) < n) :
    ∃ x, w.at? (σ.toRelSetting.slotPath ty j) = some x ∧ σ.typed x el = true := by
  obtain ⟨whole, _⟩ := laws.range_words tc ty el w cells kind element typed
  have one : σ.selectsElement ty = true := by
    unfold StateSetting.selectsElement
    rw [cells]
    show (!tc.segmented ty) = true
    rw [whole]
    rfl
  obtain ⟨i, slot⟩ := Option.isSome_iff_exists.1
    (laws.slot_inside ty el w j n typed element one len (Int.natCast_nonneg j) below)
  have same : i = j := by
    have := ((laws.run_slots tc ty cells).2 kind).1 w j i slot
    exact Int.ofNat.inj this
  subst same
  have part : (ObservationStep.index (i : Int)).part σ w ty = some (σ.toRelSetting.slotPath ty i, el) := by
    unfold ObservationStep.part
    simp only [element, slot]
  obtain ⟨x, at_⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el w _ _ typed part)
  exact ⟨x, at_, laws.slots_typed ty el w x i typed element at_⟩

/-- Reading the slot in the store returns that element. -/
theorem slot_holds (laws : StateLaws σ) {tc : TypeCells σ.Ty} (cells : σ.rangeCells = some tc)
    {s : Store} {b : Place} {ty el : σ.Ty} {w : Owned} (kind : tc.rangeKind ty ≠ none)
    (element : σ.element ty = some el) (stored : s.get? b = some (.owned w)) (typed : σ.typed w ty = true) {n : Int}
    (len : σ.measure ty "len" w = some n) {j : Nat} (below : (j : Int) < n) :
    ∃ x, s.get? (b.below [Layout.slots, j]) = some (.owned x) ∧ σ.typed x el = true := by
  obtain ⟨x, at_, fits⟩ := slot_value laws cells kind element typed len below
  refine ⟨x, ?_, fits⟩
  have path : σ.toRelSetting.slotPath ty j = [Layout.slots, j] := by
    unfold RelSetting.slotPath
    rw [show σ.slotsPath ty = [Layout.slots] from (laws.run_slots tc ty cells).1 (.inl kind) ⟨w, typed⟩]
    rfl
  rw [path] at at_
  rw [ov_get_path stored, at_]
  rfl

/-- The slots an interval selects are captured at the storage as places apart, each with a
value of the element type. -/
theorem captured_slots (laws : StateLaws σ) {tc : TypeCells σ.Ty}
    (cells : σ.rangeCells = some tc) {s : Store} {b : Place} {ty target el : σ.Ty} {w : Owned}
    (kind : tc.rangeKind ty ≠ none) (element : σ.element ty = some el) (elements : σ.element target = some el)
    (ordinary : σ.entryElement target = none) (stored : s.get? b = some (.owned w)) (typed : σ.typed w ty = true) {l u : Nat}
    (within : ∀ n, σ.measure ty "len" w = some n → (u : Int) ≤ n) (mode : RangeMode) (keys : List Place) :
    captureTyped σ target (some mode) s b
      (.range (b.run.advance l) ((offsets l u).map fun j => b.below [Layout.slots, j]) keys) = true := by
  obtain ⟨_, n, _, _, _, _, _, measure⟩ := laws.range_words tc ty el w cells kind element typed
  have most := within _ measure
  unfold captureTyped
  simp only [Bool.and_eq_true, Option.isSome_some, true_and, elements, Option.any_some, ordinary]
  refine ⟨⟨⟨beq_self_eq_true b, slots_list_apart b (offsets_nodup l u)⟩, rfl⟩, List.all_eq_true.2 fun q inside => ?_⟩
  obtain ⟨j, mem, rfl⟩ := List.mem_map.1 inside
  obtain ⟨x, at_, holds⟩ := slot_holds laws cells kind element stored typed measure
    (j := j) (by have := (Kernel.mem_offsets.1 mem).2; omega)
  refine Bool.and_eq_true_iff.2 ⟨covers_iff.2 ⟨rfl, List.prefix_append _ _⟩, ?_⟩
  unfold ownedAt
  rw [at_]
  exact typedHeld_of_typed laws holds

/-! ## A part of a run -/

/-- The run an interval takes of what a reference to a run refers to. -/
theorem part_of_run {tc : TypeCells σ.Ty} {s : Store} {ty : Option σ.Ty} {mode : RangeMode}
    {get : String → Option Held} {parent lo hi : String} {b : RunBase} {es keys : List Place} {l u : Int}
    (held : get parent = some (.range b es keys)) (lower : get lo = some (.owned (.int 64 false l)))
    (upper : get hi = some (.owned (.int 64 false u))) (least : 0 ≤ l) (order : l ≤ u) (most : u.toNat ≤ es.length) :
    runPartOf tc s ty mode get parent lo hi =
      some (.range (b.advance l.toNat) ((es.drop l.toNat).take (u.toNat - l.toNat)) keys) := by
  have bounds : 0 ≤ l ∧ l ≤ u ∧ u ≤ Int.ofNat es.length := by
    refine ⟨least, order, ?_⟩
    show u ≤ (es.length : Int)
    omega
  unfold runPartOf
  rw [held, lower, upper]
  show (guard (0 ≤ l ∧ l ≤ u ∧ u ≤ Int.ofNat es.length) : Option Unit).bind (fun _ =>
    some (Held.range (b.advance l.toNat) ((es.drop l.toNat).take (u.toNat - l.toNat)) keys)) = _
  rw [show (guard (0 ≤ l ∧ l ≤ u ∧ u ≤ Int.ofNat es.length) : Option Unit) = some () from ite_eq_left bounds]
  rfl

/-- The run the row takes of a run is that part. -/
theorem made_part {sub? : Option Subscript} {s : Store} {z u : Int} {b : RunBase} {es keys : List Place} {run : Held}
    (made : RunMade sub? s z u (.range b es keys) run) :
    u.toNat ≤ es.length ∧ run = .range (b.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat)) keys := made

theorem apart_sublist {xs ys : List Place} (sub : xs.Sublist ys) (apart : placesApart ys = true) :
    placesApart xs = true := by
  induction sub with
  | slnil => rfl
  | @cons xs ys y _ lower =>
    exact lower (Bool.and_eq_true_iff.1
      (show (ys.all (fun q => !y.overlaps q) && placesApart ys) = true from apart)).2
  | @cons_cons xs ys y sub lower =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.1
      (show (ys.all (fun q => !y.overlaps q) && placesApart ys) = true from apart)
    show (xs.all (fun q => !y.overlaps q) && placesApart xs) = true
    exact Bool.and_eq_true_iff.2
      ⟨List.all_eq_true.2 fun q inside => List.all_eq_true.1 first q (sub.subset inside), lower rest⟩

/-- A part of a run of stored elements is captured where the run is, at any type of its
elements that is no selection of a map's entries. -/
theorem captured_part {s : Store} {b : Place} {r : RunBase} {ty target el : σ.Ty} {m mode : RangeMode}
    {es keys : List Place} (whole : captureTyped σ ty (some m) s b (.range r es keys) = true)
    (element : σ.element ty = some el) (elements : σ.element target = some el)
    (ordinary : σ.entryElement target = none) (stored : r.keyed = false) (l n : Nat) :
    captureTyped σ target (some mode) s b (.range (r.advance l) ((es.drop l).take n) keys) = true := by
  have sub : ((es.drop l).take n).Sublist es := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  unfold captureTyped at whole ⊢
  simp only [Bool.and_eq_true, element, elements, Option.any_some, Option.isSome_some, true_and] at whole ⊢
  obtain ⟨⟨⟨base, apart⟩, _⟩, each⟩ := whole
  exact ⟨⟨⟨base, apart_sublist sub apart⟩, by rw [ordinary, RunBase.advance_keyed, stored]; rfl⟩,
    List.all_eq_true.2 fun q inside => List.all_eq_true.1 each q (sub.subset inside)⟩

/-! ## The sites a row stops at -/

variable {st : State σ} {v : SValuation} {act : Act σ} {lo hi : String} {parent : Option String} {z u : Int}

/-- A run whose endpoints are reversed is formed at an undefined site. -/
theorem reversed_site (ends : act.interval? = some (lo, hi, parent))
    (lower : OperandHolds σ st v lo (.owned (.int 64 false z))) (upper : OperandHolds σ st v hi (.owned (.int 64 false u)))
    (reversed : u.toNat < z.toNat) : SiteUndefined σ st v act :=
  .inr (.inr ⟨lo, hi, parent, z, u, ends, lower, upper, .inl (by omega)⟩)

/-- So is one past the elements of the run it is taken of. -/
theorem over_site {ref : String} {b : RunBase} {es keys : List Place} (ends : act.interval? = some (lo, hi, some ref))
    (lower : OperandHolds σ st v lo (.owned (.int 64 false z))) (upper : OperandHolds σ st v hi (.owned (.int 64 false u)))
    (runs : st.startsInRun (.through ref) = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some (.range b es keys)) (over : es.length < u.toNat) :
    SiteUndefined σ st v act := by
  refine .inr (.inr ⟨lo, hi, some ref, z, u, ends, lower, upper, .inr ⟨ref, es, rfl, runs, ?_, by omega⟩⟩)
  show (match contentIn (evalAll σ v st) (st.canon ref) with
    | some (.range _ es _) => some es
    | _ => none) = some es
  rw [held]

/-- A walk that stops before the act that forms its run, whose site is undefined, takes
the acts before it. -/
theorem forming_stops {α : Type} {pre post : List (Act σ)} {a b : ArrivalAt σ} {held out : SValuation → Prop}
    (taken : ActsTaken σ st pre a b held out)
    (site : ∀ v, out v → CoversUnder σ (st.applyAll pre) b v → SiteUndefined σ (st.applyAll pre) v act)
    {leaves : List RowEvent → ArrivalAt σ → Prop} {says : ArrivalAt σ → SValuation → α → Prop} {target : List ActPath}
    (why : String) : WalkTaken st (pre ++ act :: post) a held leaves says target (.stops why) :=
  fun _ => .inl ⟨pre, [], act, post, b, out, by simp, taken, fun v holds covers => .inl ⟨rfl, site v holds covers⟩⟩

end DescribeProof
end Kernel
