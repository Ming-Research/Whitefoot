import Whitefoot.OwnProofs.UpdateEvents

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
the way to that place at the boundary still is (`Inside.borrow_starts`).

At the boundary a place the borrow starts from may lie above a reached entry
target of the row, whose other contents the row does not say. Then the entry
target itself is on the way, or none of the entry targets is
(`Begins.on_way`).
-/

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
    obtain ⟨⟨b, U⟩, parts, _⟩ := J.operand (lead := fun _ => []) (rest := fun _ _ => [])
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
      obtain ⟨⟨b, U⟩, parts, _⟩ := argument_state J hx hq oneRead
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
    obtain ⟨_, sa, index, _, held, same, _⟩ := CutRow.access_at d path move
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
    have reach := J.reaches path (I.typed.2 q inside).root valid fresh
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
  obtain ⟨⟨l, hl, sl⟩, _⟩ := from_.chosen entry (I.judged.argument_place hq).2.2.1
  obtain ⟨⟨r, hr, sr⟩, _⟩ := reach.chosen entry (I.judged.argument_place hp).2.2.1
  exact (Bool.or_eq_false_iff.mp ((chosen_beside I sl sr (I.judged.pair_apart hq hp l hl r hr)).1 T inside W hW)).1

/-- At the boundary, each place the steps of `p` start from that is above `W` is
on the way to `W`: sound, but at reached entry targets none of which is above
`W`, or above one of these, which is sound. -/
theorem Begins.on_way {I : Inside d pre post e} {p : RPlace Ty} {z : Sel} (from_ : Begins I p z)
    (plain : holderOf d.context p = none → .deref ∉ p.steps)
    (valid : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x)
    (live : ∀ x, ownRoot d.context p = some x → x ∈ (d.after pre).live) (W : Place) :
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
      obtain ⟨there, v, at_, fit | ⟨_, free, off, _⟩⟩ := I.S.holder_fit I.B mem ok root targets hq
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
          exact ⟨t, RowShape.placeAt_of_typed (fun c hc => free c ((ov_covers_iff.mp over).1.symm.trans hc)) ty, fit⟩
        · obtain ⟨t, o, rfl, ty, fit⟩ := I.S.open_at hr
          have ty : d.R.rootTy d.st.frames I.s₁ (.state o) = some t := ty
          exact ⟨t, .inl (by simpa [RowEdit.addressTy, RowEdit.route] using ty), fit⟩
      obtain ⟨w, get, _⟩ := holdsFit_get fit rfl
      exact .inr ⟨r, t, placed, good_of_placed placed (RowFormedStep.value_exists (roots_exist (d.cut I.path₁)) get) fit,
        over, ne, under⟩
    · refine ⟨rowEntryTargets d.m.store d.b d.f.act d.j,
        fun g hg => Bool.eq_false_iff.mpr fun cover => hole ⟨g, hg, cover⟩, fun q hq _ => .inl ?_⟩
      obtain ⟨there, v, at_, fit | ⟨_, _, _, fit⟩⟩ := I.S.holder_fit I.B mem ok root targets hq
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

/-- Inside a call or an update, some places none of which is at or above a place
`W` an argument selects that the event does not consume: but at them, each place
the argument's steps start from that is above `W` is on the way to it. -/
theorem Inside.borrow_starts (I : Inside d pre post e)
    (low : (nodeAccesses d.widths d.context d.input pre).length ≤ d.made)
    (high : d.made ≤ (nodeAccesses d.widths d.context d.input pre).length + (accs d pre e).length) {p : RPlace Ty}
    (hp : (false, p) ∈ e.argPlaces d.context) {x : Sel}
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store d.store (d.R.rootTy d.st.frames d.store) d.f.act
      (boundSoFar d.f.act d.events) p = some x) {W : Place} (hW : W ∈ x.places) :
    ∃ gone : List Place, (∀ g ∈ gone, g.covers W = false) ∧
      ∀ z, RowOperands.startSel d.context (formationStore d.m.store d.store d.f.act p.root) d.f.act
          (boundSoFar d.f.act d.events) p = some z →
        ∀ q ∈ z.places, q.covers W = true → OnWay d.R.tc d.store (d.R.rootTy d.st.frames d.store) gone W q := by
  obtain ⟨K, J⟩ := consumed_since I (List.ne_nil_of_mem hp) d.path low high
  obtain ⟨inside, _, valid, live⟩ := I.judged.argument_place hp
  have root := (I.typed.2 p inside).root
  have reach := J.reaches d.path root valid fresh
  have beside := J.beside hp reach hW
  obtain ⟨plain, z₀, from_, _⟩ := reach
  obtain ⟨H, off, way⟩ := from_.on_way (fun through => by rwa [written_none through] at plain) valid live W
  refine ⟨K ++ H, fun g hg => (List.mem_append.mp hg).elim (beside g) (off g), fun z start q hq above => ?_⟩
  obtain rfl := (begins I root valid J.refs start).same from_
  rw [J.types]
  exact J.taken.on_way beside (way q hq above)

end Row

end EventCut
end Kernel
