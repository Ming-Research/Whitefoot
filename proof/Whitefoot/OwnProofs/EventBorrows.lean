module

public import Whitefoot.OperandsFollow
public import Whitefoot.OwnProofs.LaterAccesses

/-!
# What a direct borrow in an event's arguments is resolved from (part L4)

A reference argument forms a reference and makes no access of its own, so a row
stopped inside a call or an update may have formed one with no record of it.
Which argument made an access is not known either: an access is compared with
the event's by its index alone (`attemptRealizes`), and a literal or a borrow
makes none. So nothing here speaks of the order of the arguments.

Each access such an event makes that is no read consumes the place of an
argument, or of an update's target (`EventJudged.consumed`). The store inside
the event is the one at the boundary before it with some such places emptied
(`Consumed`, `consumed_since`). The judgment keeps each of them apart from the
place of every other argument (`EventJudged.pair_apart`), so none is at or
above a place a reference argument reaches (`Consumed.beside`), and what is on
the way to that place at the boundary still is (`Taken.on_way`). The steps the
argument writes then find an owned value at that place, a whole binding's or a
part's, whose own parts may be gone (`Inside.borrow_present`). No type is asked of the
place: the last step says what it is of the place before it.

A formation makes no access but reads before the write that ends it, so the
store it is resolved in is the boundary's (`reads_since`), and the same holds
of its place (`held_present`).

At the boundary a place the borrow starts from may lie above a reached entry
target of the row, whose other contents the row does not say. Then the entry
target itself is on the way, or none of the entry targets is
(`Begins.on_way`).
-/

@[expose] public section


namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

/-! ## A store with some places emptied -/

/-- The store `t` is `s` with the places `K` emptied one after another, the
last first in the list. Each was typed when it was taken, and was a whole root
or a part that was there. -/
inductive Taken {Ty : Type} (tc : TypeCells Ty) (rt : Root → Option Ty) (s : Store) : Store → List Place → Prop where
  | start : Taken tc rt s s []
  | next {u t : Store} {K : List Place} {T : Place} {U : Ty} (before : Taken tc rt s u K)
      (put : u.put T none = some t) (typed : RowEdit.addressTy tc u rt T = some U)
      (there : T.path = [] ∨ ∃ w, u.get? T = some (.owned w)) : Taken tc rt s t (T :: K)

section Stores
variable {Ty : Type} {tc : TypeCells Ty} {rt : Root → Option Ty} {s t : Store} {K : List Place}

/-- Steps that go on in the emptied store went on before. -/
theorem Taken.walk [DecidableEq Ty] (law : LawfulCells tc) (taken : Taken tc rt s t K) {val : Valuation} {x y : Sel}
    {ss : List (StepR Ty)} (h : CallReplay.Walk tc val t rt x ss y) : CallReplay.Walk tc val s rt x ss y := by
  induction taken with
  | start => exact h
  | next _ put typed there ih =>
    refine ih (h.before law ⟨put, ?_⟩)
    rcases there with whole | ⟨w, get⟩
    · exact .inl whole
    · exact .inr ⟨w, _, get, typed⟩

theorem Taken.sound (taken : Taken tc rt s t K) {q : Place} {gone : List Place} (good : Sound tc s rt gone q) :
    Sound tc t rt (K ++ gone) q := by
  induction taken with
  | start => exact good
  | next _ put typed there ih => exact ih.after put typed there

theorem Taken.placed (taken : Taken tc rt s t K) {v : Ty} {q : Place} (beside : ∀ g ∈ K, g.covers q = false)
    (at_ : RowFormedStep.PlaceAt tc s rt v q) : RowFormedStep.PlaceAt tc t rt v q := by
  induction taken with
  | start => exact at_
  | @next _ _ _ T _ _ put _ _ ih =>
    have no : T.covers q = false := beside T List.mem_cons_self
    have safe : T.covers q = true → q.path.length ≤ T.path.length := fun h => by rw [no] at h; cases h
    rcases ih fun g hg => beside g (List.mem_cons_of_mem _ hg) with ty | ⟨eq, word⟩
    · exact .inl ((RowEdit.addressTy_put put safe).trans ty)
    · exact .inr ⟨eq, (RowEdit.wordPos_put put safe).trans word⟩

/-- What is on the way to a place none of those emptied is above still is. -/
theorem Taken.on_way (taken : Taken tc rt s t K) {W q : Place} {gone : List Place}
    (beside : ∀ g ∈ K, g.covers W = false) (way : OnWay tc s rt gone W q) : OnWay tc t rt (K ++ gone) W q := by
  rcases way with good | ⟨Z, v, at_, good, over, ne, under⟩
  · exact .inl (taken.sound good)
  · refine .inr ⟨Z, v, taken.placed (fun g hg => ?_) at_, taken.sound good, over, ne, under⟩
    refine Bool.eq_false_iff.mpr fun cover => ?_
    have bad := ov_covers_trans cover under
    rw [beside g hg] at bad
    cases bad

/-- A place that holds something is a whole root or holds an owned value. -/
theorem part_owned {p : Place} {v : Held} (get : s.get? p = some v) :
    p.path = [] ∨ ∃ w, s.get? p = some (.owned w) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact .inl rfl
  | cons i rest =>
    right
    have here := get
    cases root : s.root? r with
    | none => simp [Store.get?, root] at get
    | some h =>
      cases h with
      | ref | range => simp [Store.get?, root] at get
      | owned a =>
        simp only [Store.get?, root] at get
        obtain ⟨w, _, eq⟩ := Option.map_eq_some_iff.mp get
        exact ⟨w, by rw [here, eq]⟩

/-- A place that none of those emptied is at or above is under no exemption
whole. -/
theorem free_beside {gone : List Place} {q : Place} (off : ∀ g ∈ gone, g.covers q = false) :
    (exemptUnder q gone).contains [] = false := by
  refine Bool.eq_false_iff.mpr fun hole => ?_
  obtain ⟨g, mem, above⟩ := RowHeldFit.covers_of_exempt hole
  rw [off g mem] at above
  cases above

/-- What is sound at a typed root, and beside what was emptied, is there and
holds an owned value. -/
theorem sound_owned (roots : RootsExist s) {gone : List Place} {q : Place} (sound : Sound tc s rt gone q)
    (rooted : ∃ T, rt q.root = some T) (off : ∀ g ∈ gone, g.covers q = false) :
    s.placeExists q = true ∧ ∃ v, s.get? q = some (.owned v) := by
  obtain ⟨holds, good⟩ := sound rooted off
  have owned : ∃ v, s.get? q = some (.owned v) := by
    obtain ⟨v, get⟩ := Option.isSome_iff_exists.mp holds
    rcases part_owned get with whole | owned
    · obtain ⟨T, hT⟩ := rooted
      have fit := (good.part T (by simpa [RowEdit.addressTy, RowEdit.route, whole] using hT)).2
      obtain ⟨w, value, _⟩ := holdsFit_get fit (free_beside off)
      exact ⟨w, value⟩
    · exact owned
  obtain ⟨v, get⟩ := owned
  exact ⟨RowFormedStep.value_exists roots get, v, get⟩

private theorem outside_content {W : Place} {gone : List Place}
    (nf : W.root.isFrozen = false) (o : ObjId) (over : (⟨.frozen o, []⟩ : Place).covers W = true) :
    FormedFit.Good tc s rt gone ⟨.frozen o, []⟩ := by
  rw [ov_frozen_covers over] at nf
  cases nf

/-- A freshly written step to `W` from a place on the way to it finds an owned
value there. -/
theorem step_there [DecidableEq Ty] (law : LawfulCells tc) {val : Valuation} {gone : List Place} {W q : Place}
    (nf : W.root.isFrozen = false) (beside : ∀ g ∈ gone, g.covers W = false) {a : StepR Ty} {z : Sel}
    (parent : RowEdit.parentFits tc s rt (.one q) a = true) (bound : (Sel.one q).stepBound tc val s a = true)
    (shape : (Sel.one q).stepShaped tc val s a = true) (sel : selStep tc val s (.one q) a = some z)
    (no : ∀ t w, a ≠ .part t w) (hW : W ∈ z.places) (way : q.covers W = true → Way tc s rt gone W q) :
    s.placeExists W = true ∧ ∃ v, s.get? W = some (.owned v) := by
  have good : FormedFit.Good tc s rt gone W := by
    rcases way_step law beside (outside_content nf) parent bound shape sel no hW (ov_covers_refl W) way with
      good | ⟨Z, _, _, _, over, ne, low⟩
    · exact good
    · exact (ne (covers_antisymm over low)).elim
  have open_ : ∀ {x : Place}, x.covers W = true → (exemptUnder x gone).contains [] = false := by
    intro x cover
    refine free_beside fun g mem => Bool.eq_false_iff.mpr fun above => ?_
    have bad := ov_covers_trans above cover
    rw [beside g mem] at bad
    cases bad
  have fits : ∀ {u : Ty}, s.placeExists W = true ∧ holdsFitExcept tc s u W gone = true →
      s.placeExists W = true ∧ ∃ v, s.get? W = some (.owned v) := by
    rintro u ⟨there, fit⟩
    obtain ⟨v, value, _⟩ := holdsFit_get fit (open_ (ov_covers_refl W))
    exact ⟨there, v, value⟩
  have nc : a ≠ .content := by
    rintro rfl
    simp only [selStep] at sel
    split at sel <;> try contradiction
    cases sel
    obtain rfl := List.mem_singleton.mp hW
    cases nf
  rcases FormedFit.child parent shape sel hW no nc with
    ⟨i, t, v, eq, ta, hg, el, pt, np⟩ | ⟨ws, t, _, eq, ta, path | ⟨i, one, storage, bounds⟩⟩ | ⟨j, t, eq, base, _⟩
  · obtain ⟨u, tu⟩ := RowEdit.field_typed ta hg np el pt
    exact fits (good.part u (eq ▸ tu))
  · exact fits (good.word (wordPos_iff.mpr ⟨q, ws, t, eq, path, ta⟩))
  · subst one
    have cover : q.covers W = true := by rw [eq]; exact ov_covers_below _ _
    rcases way cover with goodq | ⟨Z, v, placed, _, over, ne, under⟩
    · rw [eq]
      obtain ⟨there, full⟩ := bounds_there goodq (open_ cover) storage bounds
      obtain ⟨_, get⟩ := Option.isSome_iff_exists.mp full
      exact ⟨there, (part_owned get).resolve_left fun whole =>
        List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp whole).2⟩
    · exfalso
      rw [eq] at under
      rcases cover_one under with back | same
      · exact ne (covers_antisymm over back)
      · rcases placed with ty | ⟨_, word⟩
        · rw [same, RowEdit.bounds_untyped storage bounds] at ty
          cases ty
        · rw [same, RowEdit.bounds_no_word storage bounds] at word
          cases word
  · obtain ⟨_, _, u, el⟩ := RowEdit.storage_facts base
    have tu := RowEdit.slot_types base el (es := [q.below [Layout.slots, j]])
      (fun x mem => ⟨j, List.mem_singleton.mp mem⟩) _ List.mem_cons_self
    exact fits (good.part u (eq ▸ tu))

/-- Freshly written steps that end at the one place `W` find an owned value there,
where each place they start from that is above `W` has a typed root and is on
the way to it. -/
theorem walk_there [DecidableEq Ty] (law : LawfulCells tc) {val : Valuation} {W : Place} {gone : List Place}
    (nf : W.root.isFrozen = false) (beside : ∀ g ∈ gone, g.covers W = false) (roots : RootsExist s) (ss : List (StepR Ty)) {z : Sel}
    (no : ∀ t w, StepR.part t w ∉ ss)
    (starts : ∀ d ∈ z.places, d.covers W = true → (∃ T, rt d.root = some T) ∧ OnWay tc s rt gone W d)
    (h : ss.foldl (fun o a => o.bind fun x => RowEdit.freshStep tc val s rt x a) (some z) = some (.one W)) :
    s.placeExists W = true ∧ ∃ v, s.get? W = some (.owned v) := by
  have first : ∀ d ∈ z.places, (d.covers W = true → Way tc s rt gone W d ∧
      (d = W → s.placeExists d = true ∧ ∃ v, s.get? d = some (.owned v))) ∨ RowEdit.lengthPlace tc s rt d = true := by
    intro d hd
    refine .inl fun above => ?_
    obtain ⟨rooted, way⟩ := starts d hd above
    refine ⟨way.way beside above rooted, fun same => ?_⟩
    rcases way with sound | ⟨Z, _, _, _, over, ne, low⟩
    · exact sound_owned roots sound rooted (by rw [same]; exact beside)
    · exact (ne (covers_antisymm over (by rw [same]; exact low))).elim
  have last := FormedFit.steps (tc := tc) (val := val) (s := s) (rt := rt)
    (G := fun d => d.covers W = true → Way tc s rt gone W d ∧ (d = W → s.placeExists d = true ∧ ∃ v, s.get? d = some (.owned v)))
    (fun {q a y} parent bound shape sel no good d hd above =>
      ⟨way_step law beside (outside_content nf) parent bound shape sel no hd above fun h => (good h).1, fun same => by
        subst same
        exact step_there law nf beside parent bound shape sel no hd fun h => (good h).1⟩)
    ss z h no first W (List.mem_singleton_self W)
  rcases last with there | len
  · exact (there (ov_covers_refl W)).2 rfl
  · obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp len
    exact ⟨RowFormedStep.value_exists roots value, _, value⟩

/-- A consumption is of a place that holds something. -/
theorem consumed_there {P : Type} {r : StrandReach} {row next : Row P} {a : Access} {added : List RowEvent}
    (move : RowAdvance r row s a added next t) (kind : a.kind = .consume) : ∃ v, s.get? a.place = some v := by
  cases move with
  | read ha _ hg => exact ⟨_, hg⟩
  | consume _ _ hg _ => exact ⟨_, hg⟩
  | write ha _ _ => rw [ha] at kind; cases kind
  | claim _ _ hg _ _ => exact ⟨_, hg⟩

end Stores

/-! ## What the judgment says of an event's argument places -/

section Static
variable {Ty : Type} [DecidableEq Ty] {kw : ReadWidths} {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} {k : Bool}
  {p q : RPlace Ty}

omit [DecidableEq Ty] in
/-- An argument that names a place. -/
private theorem listed_argument {args : List (Arg Ty)} (mem : ∃ y ∈ args, (match y with
      | .own (.use q sp) => some (sp == .move, q)
      | .ref q => some (false, q)
      | .own (.lit _) => none) = some (k, q)) : ∃ y ∈ args, FirstEvent.argPlace y = some q := by
  obtain ⟨y, hy, eq⟩ := mem
  refine ⟨y, hy, ?_⟩
  cases y with
  | ref p =>
    simp only [Option.some.injEq, Prod.mk.injEq] at eq
    rw [← eq.2]
    rfl
  | own l =>
    cases l with
    | lit v => simp at eq
    | use p m =>
      simp only [Option.some.injEq, Prod.mk.injEq] at eq
      rw [← eq.2]
      rfl

/-- The place of an argument, or of an update's target, is one the event
names. It names no part, each reference variable it goes through is valid
before the event, and a binding of the activation it is in is live there. -/
theorem EventJudged.argument_place (J : EventJudged c a e) (mem : (k, q) ∈ e.argPlaces c) :
    q ∈ e.places ∧ namesPart q = false ∧ (∀ x, holderOf c q = some x → FirstEvent.Valid a.holders x) ∧
      ∀ x, ownRoot c q = some x → x ∈ a.live := by
  cases e with
  | call f args ws x tail =>
    simp only [Ev.argPlaces, List.mem_filterMap] at mem
    obtain ⟨y, hy, hq⟩ := listed_argument mem
    have clean : (RowEditEvents.argsFrom c args a []).2 = [] := by
      have h := J.clean
      simp only [evStep, callStep] at h
      cases x <;> exact (List.append_eq_nil_iff.mp h).1
    have places : ∀ y ∈ args, ∀ p, FirstEvent.argPlace y = some p → p ∈ (Ev.call f args ws x tail).places :=
      fun y hy p hp => List.mem_append_right _ (List.mem_filterMap.mpr ⟨y, hy, by
        cases y with
        | ref q => exact hp
        | own l =>
          cases l with
          | lit v => cases hp
          | use q m => exact hp⟩)
    obtain ⟨l, r, hx⟩ := List.append_of_mem hy
    obtain ⟨⟨b, U, _⟩, parts, _⟩ := J.operand (lead := fun _ => []) (rest := fun _ _ => [])
      (fun _ _ => by rw [List.nil_append, List.append_nil]; rfl) clean places hx hq oneRead
    exact ⟨places y hy q hq, parts, fun x hx => U.valid x (.inl hx),
      fun x hx => U.operands.restricts.live x (U.ready.2 x hx)⟩
  | update p f args ws =>
    have ok := RowShares.update_checked J.clean
    simp only [Ev.argPlaces, List.mem_cons, List.mem_filterMap] at mem
    rcases mem with eq | mem
    · obtain ⟨_, eq⟩ := Prod.mk.inj eq
      rw [eq]
      have ready := FirstEvent.access ok
      exact ⟨List.mem_cons_self, no_part ok, ready.1, ready.2⟩
    · obtain ⟨y, hy, hq⟩ := listed_argument mem
      obtain ⟨l, r, hx⟩ := List.append_of_mem hy
      obtain ⟨⟨b, U, _⟩, parts, _⟩ := argument_state J hx hq oneRead
      exact ⟨(update_judged J).1 y hy q hq, parts, fun x hx => U.valid x (.inl hx),
        fun x hx => U.operands.restricts.live x (U.ready.2 x hx)⟩
  | _ => simp [Ev.argPlaces] at mem

/-- An access of a call or an update that is no read consumes the place of an
argument the event moves, or of an update's target it takes. -/
theorem consumed_argument {n : Nat} (some_ : e.argPlaces c ≠ []) {sa : SAccess Ty}
    (mem : sa ∈ evAccesses kw c a n e) (nonread : sa.kind ≠ .read) :
    ∃ q mark, (true, q) ∈ e.argPlaces c ∧ sa = ⟨.consume, resolve a q, mark, some q, none⟩ := by
  have moved : ∀ {args : List (Arg Ty)}, sa ∈ args.flatMap (RowOperands.argAccesses kw c a) →
      ∃ q, Arg.own (.use q .move) ∈ args ∧ sa = ⟨.consume, resolve a q, false, some q, none⟩ := by
    intro args hs
    obtain ⟨y, hy, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨q, rfl, eq⟩ := operand_move hs nonread
    exact ⟨q, hy, eq⟩
  cases e with
  | call f args ws x tail =>
    obtain ⟨q, hq, eq⟩ := moved mem
    refine ⟨q, false, ?_, eq⟩
    simp only [Ev.argPlaces, List.mem_filterMap]
    exact ⟨_, hq, rfl⟩
  | update p f args ws =>
    rw [update_accesses] at mem
    rcases List.mem_append.mp mem with hs | hs
    · rcases List.mem_append.mp hs with hs | hs
      · exact absurd (resolveAccesses_read hs) nonread
      · obtain rfl := List.mem_singleton.mp hs
        by_cases take : targetConsumed c p = true
        · exact ⟨p, true, by simp [Ev.argPlaces, take], by simp [targetAccess, take]⟩
        · exact absurd (by simp [take]) nonread
    · obtain ⟨q, hq, eq⟩ := moved hs
      refine ⟨q, false, ?_, eq⟩
      simp only [Ev.argPlaces, List.mem_cons, List.mem_filterMap]
      exact .inr ⟨_, hq, rfl⟩
  | _ => exact (some_ rfl).elim

/-- A place an argument consumes is apart from the place of an argument that
does not consume its own. -/
theorem EventJudged.pair_apart (J : EventJudged c a e) (hq : (true, q) ∈ e.argPlaces c)
    (hp : (false, p) ∈ e.argPlaces c) :
    ∀ l ∈ resolve a q, ∀ r ∈ resolve a p, overlapsLoc c.tc c.proves l r = false := by
  intro l hl r hr
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
  have ne : i ≠ j := by
    rintro rfl
    rw [hi] at hj
    simp at hj
  have h := J.apart
  unfold argumentsApart at h
  have all := (Bool.and_eq_true_iff.mp h).1
  have one := List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_range.mpr (by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).1))) j (List.mem_range.mpr (by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hj).1))
  simp only [List.getElem?_map, hi, hj, Option.map_some] at one
  have one := (Bool.or_eq_true_iff.mp one).resolve_left (by simp [ne])
  have here := List.all_eq_true.mp (List.all_eq_true.mp one l hl) r hr
  refine Bool.eq_false_iff.mpr fun yes => ?_
  simp [yes] at here

end Static

/-! ## A store inside a call or an update -/

section Row
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty}

/-- The store `u` is the one at the boundary before the event with the places
`K` emptied. Each is one that an argument the event consumes, or an update's
target, reaches at the boundary, and none is in a reference variable. -/
structure Consumed (I : Inside d pre post e) (u : Store) (K : List Place) : Prop where
  taken : Taken d.R.tc (d.R.rootTy d.st.frames I.s₁) I.s₁ u K
  types : d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames I.s₁
  refs : ∀ x, d.b.isRef x = true → u.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x)
  places : ∀ T ∈ K, ∃ q y, (true, q) ∈ e.argPlaces d.context ∧ Reaches I q y ∧ T ∈ y.places

theorem Consumed.start (I : Inside d pre post e) : Consumed I I.s₁ [] :=
  ⟨.start, rfl, fun _ _ => rfl, fun _ h => by cases h⟩

/-- What a place selects in the store inside the event it selected at the
boundary. -/
theorem Consumed.reaches {I : Inside d pre post e} {K : List Place} {row : Row P} {s : Store} {acc : List RowEvent}
    (J : Consumed I s K) (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc)
    {p : RPlace Ty} (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x) {x : Sel}
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
      (boundSoFar d.f.act acc) p = some x) : Reaches I p x := by
  have plain := RowOperands.fresh_noDeref fresh
  rw [J.types] at fresh
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split] at fresh
  cases start : RowOperands.startSel d.context (formationStore d.m.store s d.f.act p.root) d.f.act
      (boundSoFar d.f.act acc) p with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z =>
    rw [start] at fresh
    have from_ : Begins I p z := begins (I.recut path) root valid J.refs start
    exact ⟨plain, z, from_, (J.taken.walk (law d) (CallReplay.Walk.of_fresh fresh)).steps⟩

/-- Every store from the boundary before a call or an update to the end of its
accesses is the boundary's with places of its arguments emptied. -/
theorem consumed_since (I : Inside d pre post e) (some_ : e.argPlaces d.context ≠ []) {row : Row P} {s : Store}
    {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    (nodeAccesses d.widths d.context d.input pre).length ≤ (RowEvent.accesses acc).length →
      (RowEvent.accesses acc).length ≤
        (nodeAccesses d.widths d.context d.input pre).length + (accs d pre e).length → ∃ K, Consumed I s K := by
  induction path with
  | entry =>
    intro le _
    rw [(RowPrefix.same_cut d.f.point .entry I.path₁ (by rw [I.count₁]; exact (Nat.le_zero.mp le).symm)).1]
    exact ⟨[], .start I⟩
  | @step row s acc a added next t path move ih =>
    intro le small
    by_cases here : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses I.acc₁).length
    · rw [(RowPrefix.same_cut d.f.point (.step path move) I.path₁ here).1]
      exact ⟨[], .start I⟩
    rw [I.count₁] at here
    rw [AttemptsRealized.count_step acc move] at le small here
    obtain ⟨K, J⟩ := ih (by omega) (by omega)
    by_cases read : a.kind = .read
    · rw [move.read_store read]
      exact ⟨K, J⟩
    obtain ⟨sa, _, index, _, held, same, _⟩ := CutRow.access_at d path move
    obtain ⟨n, count⟩ : ∃ n, (RowEvent.accesses acc).length =
        (nodeAccesses d.widths d.context d.input pre).length + n :=
      ⟨(RowEvent.accesses acc).length - (nodeAccesses d.widths d.context d.input pre).length, by omega⟩
    rw [count, node_at I.split (by omega)] at index
    obtain ⟨q, mark, hq, rfl⟩ := consumed_argument some_ (List.mem_of_getElem? index) fun h => read (same.trans h)
    have kind : a.kind = .consume := same
    obtain ⟨y, U, fresh, hT, _, _, typed⟩ := consumed_address kind held
    have put := (RowShape.advance_consume move kind).1
    obtain ⟨v, get⟩ := consumed_there move kind
    obtain ⟨inside, _, valid, _⟩ := I.judged.argument_place hq
    have nf := move.unfrozen (by rw [kind]; simp)
    replace typed := (RowEdit.address_root (RowEdit.writtenTy_of nf)).symm.trans typed
    have closed := declared (I.recut path) (I.typed.2 q inside).root valid J.refs
      (rt := d.R.rootTy d.st.frames s) (fun _ => RowEdit.writtenTy_of) fresh hT nf
    have reach := J.reaches path (I.typed.2 q inside).root valid closed
    have types := RowShares.stackRootTy_put put (RowShares.typed_apart I.S.row.toRowRun typed)
    refine ⟨a.place :: K, .next (U := U) J.taken put (by rw [← J.types]; exact typed) (part_owned get), types.trans J.types,
      fun x ref => ?_, fun T hT' => ?_⟩
    · obtain ⟨w, eq, _⟩ := HandleCount.put_root_value put
      rw [eq]
      refine (Store.root?_setRoot_other _ w fun eq => ?_).trans (J.refs x ref)
      obtain ⟨T, top, _⟩ := Option.bind_eq_some_iff.mp typed
      rw [← eq] at top
      have decl := CutRow.own_of_type (d := d) top
      simp [Body.isRef, decl] at ref
    · rcases List.mem_cons.mp hT' with rfl | old
      · exact ⟨q, y, hq, reach, hT⟩
      · exact J.places T old

/-- No place emptied is at or above one that an argument the event does not
consume reaches. -/
theorem Consumed.beside {I : Inside d pre post e} {u : Store} {K : List Place} (J : Consumed I u K) {p : RPlace Ty}
    (hp : (false, p) ∈ e.argPlaces d.context) {x : Sel} (reach : Reaches I p x) {W : Place} (hW : W ∈ x.places) :
    ∀ T ∈ K, T.covers W = false := by
  intro T hT
  obtain ⟨q, y, hq, from_, inside⟩ := J.places T hT
  obtain ⟨G, entry⟩ : ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act
    G d.input = true := I.S.row.shares
  refine Bool.eq_false_iff.mpr fun over => ?_
  have top : (d.R.rootTy d.st.frames I.s₁ T.root).isSome = true := by
    have typed : ∀ {v K}, Taken d.R.tc (d.R.rootTy d.st.frames I.s₁) I.s₁ v K → T ∈ K →
        (d.R.rootTy d.st.frames I.s₁ T.root).isSome = true := by
      intro v K taken
      induction taken with
      | start => simp
      | next _ _ addr _ ih =>
        intro mem
        rcases List.mem_cons.mp mem with rfl | earlier
        · obtain ⟨_, ty, _⟩ := Option.bind_eq_some_iff.mp addr
          rw [ty]
          rfl
        · exact ih earlier
    exact typed J.taken hT
  obtain ⟨_, ty⟩ := Option.isSome_iff_exists.mp top
  have nf := SeqRun.unfrozen_of_type ty
  obtain ⟨⟨l, hl, sl⟩, _⟩ := from_.chosen entry (I.judged.argument_place hq).2.2.1 inside top
  obtain ⟨⟨r, hr, sr⟩, _⟩ := reach.chosen entry (I.judged.argument_place hp).2.2.1 hW
    (by rw [(ov_covers_iff.mp over).1]; exact top)
  have clear := (chosen_beside I sl sr (I.judged.pair_apart hq hp l hl r hr)).1 T inside W hW
  simp [Place.clashes, Place.overlaps, nf, over] at clear

/-- At the boundary, each place the steps of `p` start from that is above `W` is
on the way to `W`: sound, but at reached entry targets none of which is above
`W`, or above one of these, which is sound. -/
theorem Begins.on_way {I : Inside d pre post e} {p : RPlace Ty} {z : Sel} (from_ : Begins I p z)
    (plain : holderOf d.context p = none → .deref ∉ p.steps)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (live : ∀ x, ownRoot d.context p = some x → x ∈ (d.after pre).live) (W : Place) (nf : W.root.isFrozen = false) :
    ∃ H : List Place, (∀ g ∈ H, g.covers W = false) ∧ ∀ q ∈ z.places, q.covers W = true →
      OnWay d.R.tc I.s₁ (d.R.rootTy d.st.frames I.s₁) H W q := by
  rcases from_ with ⟨x, held, through, root, sel⟩ | ⟨none_, R, rfl, hR⟩
  · obtain ⟨g, found, ok⟩ := valid x through
    have name : g.name = x := by simpa using List.find?_some found
    subst name
    have mem := List.mem_of_find?_eq_some found
    have targets := (RowFormedStep.held_parts sel).1
    by_cases hole : ∃ r ∈ rowEntryTargets d.m.store d.b d.f.act d.j, r.covers W = true
    · obtain ⟨r, hr, under⟩ := hole
      refine ⟨[], fun _ h => (by cases h), fun q hq above => ?_⟩
      obtain ⟨there, present⟩ := I.S.holder_fit I.B mem ok root targets hq
      have outside := (ov_frozen_covers above).symm.trans nf
      obtain ⟨v, at_, fit | ⟨_, free, off, _⟩⟩ := present.resolve_left fun h => by simp [outside] at h
      · exact .inl (good_of_placed at_ there fit)
      have no : r.covers q = false := off r hr
      have over : q.covers r = true := (comparable above under).resolve_right fun h => by rw [no] at h; cases h
      have ne : q ≠ r := fun eq => by
        rw [eq, ov_covers_refl] at no
        cases no
      obtain ⟨t, placed, fit⟩ : ∃ t, RowFormedStep.PlaceAt d.R.tc I.s₁ (d.R.rootTy d.st.frames I.s₁) t r ∧
          holdsFitExcept d.R.tc I.s₁ t r [] = true := by
        rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨t, fit, ty⟩ := I.S.entry_at hr
          exact ⟨t, RowShape.placeAt_of_typed (fun c hc => free c ((ov_covers_iff.mp over).1.symm.trans hc)) ((ov_frozen_covers under).symm.trans nf) ty, fit⟩
        · obtain ⟨t, o, rfl, ty, fit⟩ := I.S.open_at hr
          have ty : d.R.rootTy d.st.frames I.s₁ (.state o) = some t := ty
          exact ⟨t, .inl (by simpa [RowEdit.addressTy, RowEdit.route] using ty), fit⟩
      obtain ⟨w, get, _⟩ := holdsFit_get fit rfl
      exact .inr ⟨r, t, placed, good_of_placed placed (RowFormedStep.value_exists (roots_exist (d.cut I.path₁)) get) fit,
        over, ne, under⟩
    · refine ⟨rowEntryTargets d.m.store d.b d.f.act d.j,
        fun g hg => Bool.eq_false_iff.mpr fun cover => hole ⟨g, hg, cover⟩, fun q hq above => .inl ?_⟩
      obtain ⟨there, present⟩ := I.S.holder_fit I.B mem ok root targets hq
      have outside := (ov_frozen_covers above).symm.trans nf
      obtain ⟨v, at_, fit | ⟨_, _, _, fit⟩⟩ := present.resolve_left fun h => by simp [outside] at h
      · exact (good_of_placed at_ there fit).mono fun _ h => by cases h
      · exact good_of_placed at_ there fit
  · refine ⟨[], fun _ h => (by cases h), fun q hq _ => .inl ?_⟩
    obtain rfl := List.mem_singleton.mp hq
    rcases hR with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · refine root_good rfl fun u ty => ?_
      have decl : d.b.decl? y = some (u, .own) := CutRow.own_of_type (d := d) (u := I.s₁) ty
      have own : d.context.body.isOwn y = true := by
        show d.b.isOwn y = true
        simp [Body.isOwn, decl]
      have active : d.f.act ∈ I.s₁.acts := (I.B.ready I.inside).active
      exact ⟨binding_there active _, live_fit I.B.live (live y (by simp [ownRoot, hy, own, plain none_])) decl⟩
    · exact root_good rfl fun u ty => ⟨rfl, (d.cut I.path₁).constant_fit ty⟩

/-- An argument that goes through no reference variable starts at a binding the
body declares own. -/
theorem argument_own {c : Ctx Ty} {p : RPlace Ty} (referent : argumentReferentTyped c.body p = true)
    (none_ : holderOf c p = none) {y : String} (root : p.root = .binding y) : c.body.isOwn y = true := by
  obtain ⟨start, steps⟩ := p
  obtain rfl : start = .binding y := root
  cases steps with
  | nil => exact (Bool.and_eq_true_iff.mp referent).1
  | cons s rest =>
    cases s with
    | deref =>
      have isRef : c.body.isRef y = true := (Bool.and_eq_true_iff.mp referent).1
      have none_ : (if c.body.isRef y then some y else none) = none := none_
      rw [ite_eq_left isRef] at none_
      cases none_
    | _ => exact (Bool.and_eq_true_iff.mp referent).1

/-- So does the place of a formation. -/
theorem formed_own {c : Ctx Ty} {p : RPlace Ty} (slot : slotRootTyped c.body p = true)
    (none_ : holderOf c p = none) {y : String} (root : p.root = .binding y) : c.body.isOwn y = true := by
  obtain ⟨start, steps⟩ := p
  obtain rfl : start = .binding y := root
  rcases Bool.or_eq_true_iff.mp slot with own | ref
  · exact own
  obtain ⟨isRef, head⟩ := Bool.and_eq_true_iff.mp ref
  cases steps with
  | nil => simp at head
  | cons s rest =>
    obtain rfl : s = .deref := by simpa using head
    have none_ : (if c.body.isRef y then some y else none) = none := none_
    rw [ite_eq_left isRef] at none_
    cases none_

/-- Each place the steps of a written place start from has a typed root. -/
theorem Begins.rooted {I : Inside d pre post e} {p : RPlace Ty} {z : Sel} (from_ : Begins I p z)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (own : holderOf d.context p = none → ∀ y, p.root = .binding y → d.b.isOwn y = true)
    (typed : (d.b.placeTy d.R.tc p).isSome = true) :
    ∀ q ∈ z.places, q.root.isFrozen = false → ∃ T, d.R.rootTy d.st.frames I.s₁ q.root = some T := by
  intro q hq nf
  rcases from_ with ⟨x, held, through, root, sel⟩ | ⟨none_, R, rfl, hR⟩
  · obtain ⟨g, found, ok⟩ := valid x through
    have name : g.name = x := by simpa using List.find?_some found
    subst name
    obtain ⟨_, ⟨inside, _⟩ | ⟨_, at_, _⟩⟩ :=
      I.S.holder_fit I.B (List.mem_of_find?_eq_some found) ok root (RowFormedStep.held_parts sel).1 hq
    · rw [nf] at inside; cases inside
    exact at_.rooted
  · obtain rfl := List.mem_singleton.mp hq
    obtain ⟨start, steps⟩ := p
    rcases hR with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain rfl : start = .binding y := hy
      have own : d.b.isOwn y = true := own none_ y rfl
      cases decl : d.b.decl? y with
      | none => simp [Body.isOwn, decl] at own
      | some v =>
        obtain ⟨t, mode⟩ := v
        cases mode with
        | own => exact ⟨t, type_of_decl (d.cut I.path₁) I.s₁ decl⟩
        | ref =>
          have no : (some BindMode.ref == some BindMode.own) = true := by
            simpa only [Body.isOwn, decl, Option.map_some] using own
          exact absurd no (by decide)
    · obtain rfl : start = .constant y := hy
      cases const : d.b.consts.find? (·.1 == y) with
      | none => simp [Body.placeTy, const] at typed
      | some v =>
        cases found : d.R.prog.findSome? fun b => (b.consts.find? (·.1 == y)).map Prod.snd with
        | some T => exact ⟨T, found⟩
        | none =>
          have none_ := List.findSome?_eq_none_iff.mp found d.b (List.mem_of_getElem? d.body)
          simp [const] at none_

/-- In the stack typing a step from a single place needs an address
outside frozen storage. A content step can end at a frozen root, whose
value is given by the type of the handle at that address. -/
private theorem frozen_step {q r : Place} {a : StepR Ty} {y : Sel}
    (parent : RowEdit.parentFits d.R.tc d.store (d.R.rootTy d.st.frames d.store) (.one q) a = true)
    (shape : (Sel.one q).stepShaped d.R.tc (d.R.val d.m d.f) d.store a = true)
    (step : selStep d.R.tc (d.R.val d.m d.f) d.store (.one q) a = some y)
    (no : ∀ t w, a ≠ .part t w) (mem : r ∈ y.places) (inside : r.root.isFrozen = true) :
    d.store.placeExists r = true ∧ d.store.holds r = true := by
  by_cases cross : a = .content
  · subst a
    simp only [selStep] at step
    split at step <;> try contradiction
    rename_i o get
    cases step
    obtain rfl := List.mem_singleton.mp mem
    simp only [RowEdit.parentFits] at parent
    obtain ⟨t, addr, h⟩ := any_witness (Bool.and_eq_true_iff.mp parent).1
    obtain ⟨u, ty⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp h).2
    have head : RowEdit.handleHead d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = some (o, u) := by
      change d.R.tc.frozenType t = some u at ty
      simp [RowEdit.handleHead, get, addr, ty]
    obtain ⟨v, value, _⟩ := d.contents o u (.head head)
    exact ⟨frozen_exists rfl, by simp [Store.holds, Store.get?, value]⟩
  have outside : q.root.isFrozen = false ∧ r.root = q.root := by
    rcases FormedFit.child parent shape step mem no cross with
      ⟨_, _, _, rfl, addr, _⟩ | ⟨_, _, _, rfl, addr, _⟩ | ⟨_, _, rfl, storage, _⟩
    · exact ⟨SeqRun.unfrozen_of_address addr, rfl⟩
    · exact ⟨SeqRun.unfrozen_of_address addr, rfl⟩
    · obtain ⟨_, addr, _⟩ := Option.bind_eq_some_iff.mp storage
      exact ⟨SeqRun.unfrozen_of_address addr, rfl⟩
  rw [outside.2, outside.1] at inside
  cases inside

theorem Begins.frozen {I : Inside d pre post e} {p : RPlace Ty} {z : Sel} (from_ : Begins I p z)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (q : Place) (hq : q ∈ z.places) (inside : q.root.isFrozen = true) :
    d.store.placeExists q = true ∧ d.store.holds q = true := by
  rcases from_ with ⟨x, held, through, root, sel⟩ | ⟨_, R, rfl, hR⟩
  · obtain ⟨g, found, ok⟩ := valid x through
    have name : g.name = x := by simpa using List.find?_some found
    subst name
    obtain ⟨there, ⟨_, full⟩ | ⟨_, at_, _⟩⟩ :=
      I.S.holder_fit I.B (List.mem_of_find?_eq_some found) ok root (RowFormedStep.held_parts sel).1 hq
    · exact frozen_kept I.path₁ inside there full
    obtain ⟨_, ty⟩ := at_.rooted
    rw [SeqRun.unfrozen_of_type ty] at inside
    cases inside
  · obtain rfl := List.mem_singleton.mp hq
    rcases hR with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases inside

/-- Inside an event, the one place that a place it names selects exists and
holds an owned value, where none of the places emptied since the boundary is at or
above it. What it holds may lack parts. -/
theorem Consumed.present {I : Inside d pre post e} {K : List Place} (J : Consumed I d.store K) {p : RPlace Ty}
    (inside : p ∈ e.places) (parts : namesPart p = false)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (live : ∀ x, ownRoot d.context p = some x → x ∈ (d.after pre).live)
    (own : holderOf d.context p = none → ∀ y, p.root = .binding y → d.b.isOwn y = true)
    (typed : (d.b.placeTy d.R.tc p).isSome = true) {W : Place}
    (beside : Reaches I p (.one W) → ∀ T ∈ K, T.covers W = false)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
      (boundSoFar d.f.act d.events) p = some (.one W)) :
    d.store.placeExists W = true ∧ ∃ v, d.store.get? W = some (.owned v) := by
  have root := (I.typed.2 p inside).root
  have reach := J.reaches d.path root valid fresh
  have beside := beside reach
  obtain ⟨plain, z₀, from_, _⟩ := reach
  have rooted := from_.rooted valid own typed
  have no : ∀ t w, StepR.part t w ∉ (writtenSteps d.context p).2 := by
    intro t w bad
    have hit : namesPart p = true := List.any_eq_true.mpr ⟨_, written_sub bad, rfl⟩
    rw [parts] at hit
    cases hit
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split] at fresh
  cases start : RowOperands.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
      (boundSoFar d.f.act d.events) p with
  | none =>
    rw [start, FormedFit.fold_none] at fresh
    cases fresh
  | some z =>
    rw [start] at fresh
    obtain rfl := (begins I root valid J.refs start).same from_
    cases nf : W.root.isFrozen with
    | true =>
      have last := FormedFit.steps (tc := d.R.tc) (val := d.R.val d.m d.f) (s := d.store)
        (rt := d.R.rootTy d.st.frames d.store)
        (G := fun q => q.root.isFrozen = true → d.store.placeExists q = true ∧ d.store.holds q = true)
        (fun parent _ shape step part _ _ mem => frozen_step (d := d) parent shape step part mem)
        _ _ fresh no (fun q hq => .inl (from_.frozen valid q hq)) W (List.mem_singleton_self W)
      rcases last with held | length
      · obtain ⟨there, full⟩ := held nf
        obtain ⟨v, get⟩ := Option.isSome_iff_exists.mp full
        refine ⟨there, ?_⟩
        rcases part_owned get with whole | owned
        · obtain ⟨o, root⟩ : ∃ o, W.root = .frozen o := by
            cases hr : W.root <;> simp [hr, Root.isFrozen] at nf
            exact ⟨_, rfl⟩
          have atRoot : d.m.store.root? (.frozen o) = some v := by
            rw [← RowEdit.frozen_root (RowEdit.prefix_frozen d.path) o]
            simpa [Store.get?, whole, root] using get
          have own := StackOrder.object_owned d.reached (k := .frozen) (o := o) atRoot
          cases v with
          | owned v => exact ⟨v, get⟩
          | _ => cases own
        · exact owned
      · obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp length
        exact ⟨RowFormedStep.value_exists (roots_exist d) value, _, value⟩
    | false =>
      obtain ⟨H, off, way⟩ := from_.on_way (fun through => by rwa [written_none through] at plain) valid live W nf
      refine walk_there (law d) nf (gone := K ++ H) (fun g hg => (List.mem_append.mp hg).elim (beside g) (off g))
        (roots_exist d) _ no (fun q hq above => ⟨?_, ?_⟩) fresh
      · rw [J.types]
        exact rooted q hq ((ov_frozen_covers above).symm.trans nf)
      · rw [J.types]
        exact J.taken.on_way beside (way q hq above)

/-- Inside a call or an update, the one place an argument selects that the
event does not consume exists and holds an owned value. What it holds may lack parts:
those the event has taken before are none of them at or above it. -/
theorem Inside.borrow_present (I : Inside d pre post e)
    (low : (nodeAccesses d.widths d.context d.input pre).length ≤ d.made)
    (high : d.made ≤ (nodeAccesses d.widths d.context d.input pre).length + (accs d pre e).length) {p : RPlace Ty}
    (hp : (false, p) ∈ e.argPlaces d.context) (referent : argumentReferentTyped d.b p = true)
    (typed : (d.b.placeTy d.R.tc p).isSome = true) {W : Place}
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
      (boundSoFar d.f.act d.events) p = some (.one W)) :
    d.store.placeExists W = true ∧ ∃ v, d.store.get? W = some (.owned v) := by
  obtain ⟨K, J⟩ := consumed_since I (List.ne_nil_of_mem hp) d.path low high
  obtain ⟨inside, parts, valid, live⟩ := I.judged.argument_place hp
  exact J.present inside parts valid live (fun none_ _ root => argument_own (c := d.context) referent none_ root) typed
    (fun reach => J.beside hp reach (List.mem_singleton_self W)) fresh

/-- The store is the boundary's until the event makes an access that is no
read. -/
theorem reads_since (I : Inside d pre post e) {n : Nat} (inside : n ≤ (accs d pre e).length)
    (reads : ∀ i < n, ∀ sa, (accs d pre e)[i]? = some sa → sa.kind = .read) {row : Row P} {s : Store}
    {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) :
    (nodeAccesses d.widths d.context d.input pre).length ≤ (RowEvent.accesses acc).length →
      (RowEvent.accesses acc).length ≤ (nodeAccesses d.widths d.context d.input pre).length + n → s = I.s₁ := by
  induction path with
  | entry =>
    intro le _
    exact (RowPrefix.same_cut d.f.point .entry I.path₁ (by rw [I.count₁]; exact (Nat.le_zero.mp le).symm)).1
  | @step row s acc a added next t path move ih =>
    intro le small
    by_cases here : (RowEvent.accesses (acc ++ added)).length = (RowEvent.accesses I.acc₁).length
    · exact (RowPrefix.same_cut d.f.point (.step path move) I.path₁ here).1
    rw [I.count₁] at here
    rw [AttemptsRealized.count_step acc move] at le small here
    obtain ⟨sa, _, index, _, _, same, _⟩ := CutRow.access_at d path move
    obtain ⟨k, count⟩ : ∃ k, (RowEvent.accesses acc).length =
        (nodeAccesses d.widths d.context d.input pre).length + k :=
      ⟨(RowEvent.accesses acc).length - (nodeAccesses d.widths d.context d.input pre).length, by omega⟩
    rw [count, node_at I.split (by omega)] at index
    rw [move.read_store (same.trans (reads k (by omega) sa index))]
    exact ih (by omega) (by omega)

/-! ## An argument the node names -/

/-- A row makes no access past its node's. -/
theorem made_le (d : RowPart C P Ty) : d.made ≤ (nodeAccesses d.widths d.context d.input d.node.evs).length := by
  refine Nat.le_of_not_lt fun lt => ?_
  obtain ⟨_, _, _, _, _, _, _, _, path₁, move, count, _⟩ := CutRow.cut_at d.path lt
  obtain ⟨sa, _, index, _⟩ := CutRow.access_at d path₁ move
  rw [count, List.getElem?_eq_none (Nat.le_refl _)] at index
  cases index

/-- The accesses of a call or an update are its node's last: only the scope
exits of a self-tail call come after it. -/
theorem call_last (d : RowPart C P Ty) (split : d.node.evs = pre ++ e :: post) {args : List (Arg Ty)}
    (passes : e.argumentList = some args) :
    (nodeAccesses d.widths d.context d.input d.node.evs).length =
      (nodeAccesses d.widths d.context d.input pre).length + (accs d pre e).length := by
  have quiet : ∀ (a : AState Ty) (k : Nat), nodeAccessesFrom d.widths d.context k a post = [] := by
    intro a k
    have formed := d.formed
    simp only [nodeFormed, Bool.and_eq_true] at formed
    have ends : tailCallEnds d.node.evs = true := formed.1.1.1.1.1.1.1.1.2
    have goes := formed.1.1.1.1.1.1.1.1.1.1
    rw [split] at ends goes
    cases tail : e.isTailCall with
    | true => exact exits_quiet post a k (StateLanding.exits_after ends tail)
    | false =>
      cases post with
      | nil => rfl
      | cons y post =>
        have here : (!e.endsStep) = true := List.all_eq_true.mp goes e (by
          rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_cons]
          simp)
        cases e with
        | call f xs ws ds again => cases again <;> simp [Ev.isTailCall, Ev.endsStep] at tail here
        | update => simp [Ev.endsStep] at here
        | _ => simp [Ev.argumentList] at passes
  rw [split]
  unfold nodeAccesses
  rw [nodeAccessesFrom_append, List.length_append, nodeAccessesFrom, quiet, List.append_nil, Nat.zero_add]
  rfl

/-- A reference argument names a place of the body that has a type, and goes
through a reference variable where that is what it starts from. -/
theorem argument_typed (d : RowPart C P Ty) (mem : e ∈ d.node.evs) {args : List (Arg Ty)} {i : Nat} {p : RPlace Ty}
    (passes : e.argumentList = some args) (at_ : args[i]? = some (.ref p)) :
    (false, p) ∈ e.argPlaces d.context ∧ argumentReferentTyped d.b p = true ∧
      (d.b.placeTy d.R.tc p).isSome = true := by
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) mem).1
  have one : ∀ (cb : Body Ty) (off : Nat), argsTyped d.R.tc d.b cb args off = true →
      argumentReferentTyped d.b p = true ∧ (d.b.placeTy d.R.tc p).isSome = true := by
    intro cb off h
    unfold argsTyped at h
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
    cases param : cb.params[i + off]? with
    | none => simp [at_, param] at h
    | some x =>
      obtain ⟨_, _, mode⟩ := x
      cases mode with
      | own => simp [at_, param] at h
      | ref =>
        simp only [at_, param, Bool.and_eq_true] at h
        refine ⟨h.1.1.1.1, ?_⟩
        cases ty : d.b.placeTy d.R.tc p with
        | none => simp [ty] at h
        | some _ => rfl
  cases e with
  | call f xs ws ds tail =>
    obtain rfl : xs = args := Option.some.inj passes
    refine ⟨?_, ?_⟩
    · simp only [Ev.argPlaces, List.mem_filterMap]
      exact ⟨_, List.mem_of_getElem? at_, rfl⟩
    · unfold evTyped at typed
      cases callee : d.R.prog[f]? with
      | none => simp [callee] at typed
      | some cb =>
        simp only [callee, Bool.and_eq_true] at typed
        exact one cb 0 typed.1.1
  | update q f xs ws =>
    obtain rfl : xs = args := Option.some.inj passes
    refine ⟨?_, ?_⟩
    · simp only [Ev.argPlaces, List.mem_cons, List.mem_filterMap]
      exact .inr ⟨_, List.mem_of_getElem? at_, rfl⟩
    · unfold evTyped at typed
      cases callee : d.R.prog[f]? with
      | none => simp [callee] at typed
      | some cb =>
        cases ty : d.b.placeTy d.R.tc q with
        | none => simp [callee, ty] at typed
        | some _ =>
          simp only [callee, ty, Bool.and_eq_true] at typed
          exact one cb 1 typed.2
  | _ => simp [Ev.argumentList] at passes

/-- The place of a borrow that is its node's argument exists and holds
an owned value, in the store in which the row resolves it. -/
theorem follows_present (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) {left : Nat} {W : Place}
    (follows : borrowFollows d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
      (boundSoFar d.f.act d.events) d.input d.node.evs left W = true) :
    d.store.placeExists W = true ∧ ∃ v, d.store.get? W = some (.owned v) := by
  obtain ⟨n, inside, here⟩ := List.any_eq_true.mp follows
  have lt := List.mem_range.mp inside
  obtain ⟨none_, here⟩ := Bool.and_eq_true_iff.mp here
  have empty : nodeAccesses d.widths d.context d.input (d.node.evs.take n) = [] := List.isEmpty_iff.mp none_
  have split : d.node.evs = d.node.evs.take n ++ d.node.evs[n] :: d.node.evs.drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
  rw [List.getElem?_eq_getElem lt, Option.bind_some] at here
  cases passes : d.node.evs[n].argumentList with
  | none => simp [passes] at here
  | some args =>
    rw [passes, Option.bind_some] at here
    by_cases fits : left ≤ args.length
    case neg => simp [fits] at here
    simp only [fits, ↓reduceIte] at here
    generalize args.length - left = i at here
    cases at_ : args[i]? with
    | none => simp [at_] at here
    | some y =>
      cases y with
      | own l => simp [at_] at here
      | ref p =>
        cases fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store)
            d.f.act (boundSoFar d.f.act d.events) p with
        | none => simp [at_, fresh] at here
        | some z =>
          cases z with
          | elems => simp [at_, fresh] at here
          | one r =>
            simp only [at_, fresh, beq_iff_eq] at here
            subst here
            obtain ⟨I⟩ := inside_at d headers named states (partBoundariesHold C P Ty d named) split
              (by rw [empty]; exact Nat.zero_le _)
            obtain ⟨mem, referent, typed⟩ := argument_typed d (List.getElem_mem lt) passes at_
            exact I.borrow_present (by rw [empty]; exact Nat.zero_le _)
              (Nat.le_trans (made_le d) (Nat.le_of_eq (call_last d split passes))) mem referent typed fresh

/-- The place of a borrow that the node forms for the binding that holds it
exists and holds an owned value, in the store in which the row resolves it. -/
theorem held_present (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true) {x : String} {W : Place}
    (follows : heldFollows d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
      (boundSoFar d.f.act d.events) d.input d.node.evs d.made x W = true) :
    d.store.placeExists W = true ∧ ∃ v, d.store.get? W = some (.owned v) := by
  obtain ⟨n, inside, here⟩ := List.any_eq_true.mp follows
  have lt := List.mem_range.mp inside
  obtain ⟨count, here⟩ := Bool.and_eq_true_iff.mp here
  have count : (nodeAccesses d.widths d.context d.input (d.node.evs.take (n + 1))).length = d.made + 1 :=
    beq_iff_eq.mp count
  have split : d.node.evs = d.node.evs.take n ++ d.node.evs[n] :: d.node.evs.drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have upto : d.node.evs.take (n + 1) = d.node.evs.take n ++ [d.node.evs[n]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem lt, Option.toList_some]
  rw [List.getElem?_eq_getElem lt] at here
  generalize d.node.evs[n] = e at split upto here
  cases e with
  | formRef y p =>
    cases fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store)
        d.f.act (boundSoFar d.f.act d.events) p with
    | none => simp [fresh] at here
    | some z =>
      cases z with
      | elems => simp [fresh] at here
      | one r =>
        simp only [fresh, Bool.and_eq_true, beq_iff_eq] at here
        obtain ⟨_, rfl⟩ := here
        have one : ∀ (k : Nat) (a : AState Ty), nodeAccessesFrom d.widths d.context k a [Ev.formRef y p] =
            evAccesses d.widths d.context a k (.formRef y p) := fun _ _ => List.append_nil _
        have size : (nodeAccesses d.widths d.context d.input (d.node.evs.take (n + 1))).length =
            (nodeAccesses d.widths d.context d.input (d.node.evs.take n)).length +
              (accs d (d.node.evs.take n) (.formRef y p)).length := by
          rw [upto]
          unfold nodeAccesses
          rw [nodeAccessesFrom_append, List.length_append, one, Nat.zero_add]
          rfl
        have parts_ : (accs d (d.node.evs.take n) (.formRef y p)).length =
            (resolveAccesses d.widths d.context (d.after (d.node.evs.take n)) p).length + 1 := by
          show (resolveAccesses d.widths d.context (d.after (d.node.evs.take n)) p ++
            [(⟨.write, [bindingLoc y], false, none, none⟩ : SAccess Ty)]).length = _
          rw [List.length_append]
          rfl
        obtain ⟨I⟩ := inside_at d headers named states (partBoundariesHold C P Ty d named) split (by omega)
        have same := reads_since I (n := (resolveAccesses d.widths d.context (d.after (d.node.evs.take n)) p).length)
          (by omega) (fun i lt sa at_ => by
            have at_ : (resolveAccesses d.widths d.context (d.after (d.node.evs.take n)) p ++
              [(⟨.write, [bindingLoc y], false, none, none⟩ : SAccess Ty)])[i]? = some sa := at_
            rw [List.getElem?_append_left lt] at at_
            exact resolveAccesses_read (List.mem_of_getElem? at_)) d.path
          (show _ ≤ d.made by omega) (show d.made ≤ _ by omega)
        have J : Consumed I d.store [] := by
          rw [same]
          exact .start I
        have ok : formationRejection d.context (d.after (d.node.evs.take n)) p = none := by
          have clean := I.judged.clean
          simp only [evStep, formRef] at clean
          split at clean
          · simp at clean
          · assumption
        have ready := FirstEvent.formation ok
        obtain ⟨slot, typed⟩ : slotRootTyped d.b p = true ∧ (d.b.placeTy d.R.tc p).isSome = true := by
          have typed := I.typed.1
          simp only [evTyped] at typed
          split at typed
          · rename_i ty
            exact ⟨(Bool.and_eq_true_iff.mp typed).1, by rw [ty]; rfl⟩
          · cases typed
        exact J.present (by simp [Ev.places]) (RowPrefixReferencesProof.formation_checks ok).1 ready.1 ready.2
          (fun none_ _ root => formed_own (c := d.context) slot none_ root) typed (fun _ _ h => by cases h) fresh
  | _ => simp at here

end Row

end EventCut
end Kernel
