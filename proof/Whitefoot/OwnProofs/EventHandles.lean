import Whitefoot.OwnProofs.EntryKeySets
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.RowFound

/-!
# An event keeps the types of the handles it moves

An event of a node reads and then writes. What it reads at the places of its
operands it finds in a sound store, so it finds only handles of the list `H` at
their types (`reads_sound`). What a write leaves is, by `evWrites`, one of the
values found, a part or an aggregate of them, a literal, or a value the event
hands on, whose handles the row premise puts among those found. So the store
after the event is sound too, and what the event hands on is of the list
(`event_kept`). An event is judged by where it writes, never by the control its
row ends with.
-/

namespace Kernel
namespace HandleTypes

open RowShape

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The typed handles the event `e` after `pre` hands on. -/
abbrev Handed (d : RowRun C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) : List (ObjId × ObjKind × Ty) :=
  handlesHandedOn d.widths d.context d.R.prog (d.captures pre).input d.snapshot (RowEvent.accesses d.events) d.ctl
    pre.length (d.captures pre).accesses e

/-- The typed handles the accesses of the event `e` after `pre` found. -/
abbrev FoundBy (d : RowRun C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) : List (ObjId × ObjKind × Ty) :=
  handlesFound d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
    (d.captures pre).accesses e

/-! ## The values of operands -/

section Found
variable {d : RowRun C P Ty} {H : List (ObjId × ObjKind × Ty)} {pre : List (Ev Ty)}

theorem Founds.left {left A B : List (SAccess Ty)} (h : Founds d H pre left (A ++ B)) : Founds d H pre left A :=
  fun i sa hi => h i sa (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)

theorem Founds.right {left A B : List (SAccess Ty)} (h : Founds d H pre left (A ++ B)) :
    Founds d H pre (left ++ A) B := fun i sa hi p t g hp ty found =>
  h (A.length + i) sa (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi)
    p t g hp ty (by
      rw [← found, List.length_append]
      congr 1
      omega)

/-- The value an operand gives is a literal without a handle, or found. -/
theorem leaf_found {l : Leaf Ty} {left more : List (SAccess Ty)}
    (founds : Founds d H pre left (leafAccesses d.widths d.context (d.captures pre).input l ++ more))
    (lits : ∀ v, l = .lit v → Bare v) {h : Held} {u : Ty}
    (val : leafValue d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
      ((d.captures pre).accesses + left.length) l = some h)
    (ty : leafTyped d.R.tc d.b u l = true) : GoodHeld d.R.tc H u h := by
  cases l with
  | lit v =>
    obtain rfl := Option.some.inj val
    exact (lits v rfl).good
  | use p m =>
    rcases leaf_split d.widths d.context (d.captures pre).input p m with ⟨kind, _, eq, gives⟩ | ⟨_, _, _, _, gives⟩
    · rw [eq, List.append_assoc] at founds
      refine founds.right 0 _ rfl p u h rfl (by simpa [leafTyped] using ty) ?_
      rw [← val, gives, List.length_append]
      congr 1
      omega
    · -- a captured length is a number, which holds no handle
      rw [gives] at val
      obtain ⟨_, _, count⟩ := Option.bind_eq_some_iff.mp val
      obtain ⟨_, rfl⟩ := capturedCount_some count
      exact (bare_of_handles (by simp [Owned.handles])).good

theorem leaves_found : ∀ (ls : List (Leaf Ty)) {left more : List (SAccess Ty)},
    Founds d H pre left (ls.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ more) →
    ∀ (i : Nat) l h u, ls[i]? = some l →
      (leafValues d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        ((d.captures pre).accesses + left.length) ls)[i]? = some (some h) →
      (∀ v, l = .lit v → Bare v) → leafTyped d.R.tc d.b u l = true → GoodHeld d.R.tc H u h
  | [], _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | l :: ls, left, more, founds, i, l', h, u, hl, val, lits, ty => by
    rw [List.flatMap_cons, List.append_assoc] at founds
    cases i with
    | zero =>
      simp only [leafValues, List.getElem?_cons_zero, Option.some.injEq] at hl val
      subst hl
      exact leaf_found founds lits val ty
    | succ i =>
      simp only [leafValues, List.getElem?_cons_succ] at hl val
      exact leaves_found ls founds.right i l' h u hl
        (by rw [List.length_append, ← Nat.add_assoc]; exact val) lits ty

end Found

/-! ## The writes of an event -/

variable {d : RowContext C P Ty} {H : List (ObjId × ObjKind × Ty)} {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
  {prior : List RowEvent}

/-- A name the body does not declare, and no argument's temporary, has no
type. -/
theorem no_name {y : String} (none_ : d.b.decl? y = none) (ne : ∀ i, y ≠ tempName "arg" i) {T : Ty} :
    ¬ Named d.R d.fn y T := by
  rintro (⟨b, body, decl⟩ | ⟨i, eq, _⟩)
  · obtain rfl := Option.some.inj (d.body.symm.trans body)
    rw [none_] at decl
    cases decl
  · exact ne i eq

/-- No operand of the event is a literal that holds a handle. -/
theorem lit_bare (S : Here d pre e post s prior) (plain : literalsWithoutHandles d.R.prog = true) {v : Owned}
    (mem : Leaf.lit v ∈ e.operands) : Bare v := by
  refine bare_of_handles ?_
  unfold literalsWithoutHandles at plain
  simp only [List.all_eq_true] at plain
  have h := plain d.b (List.mem_of_getElem? d.body) d.whole (List.mem_of_getElem? d.atWhole) e
    (d.mem_whole S.mem) _ mem
  simpa [Leaf.lit?] using h

/-- What an access that writes may leave: at a written place, only handles of
the list at the place's type; in a binding, at the type its function gives it;
or no handle. -/
def Takes (d : RowContext C P Ty) (H : List (ObjId × ObjKind × Ty)) (pre : List (Ev Ty)) (sa : SAccess Ty) (h : Held) :
    Prop :=
  (∃ p, sa.place = some p ∧ RowEditEvents.Kept d.context (d.captures pre).input p ∧
    sa.locs = resolve (d.captures pre).input p ∧ ∀ t, d.b.placeTy d.R.tc p = some t → GoodHeld d.R.tc H t h) ∨
  (∃ y, sa.locs = [bindingLoc y] ∧ ∀ T, Named d.R d.fn y T → GoodHeld d.R.tc H T h) ∨
  ∀ v, h = .owned v → Bare v

/-- The writes of an event leave a sound store where each leaves what it may. -/
theorem writes_sound (S : Here d pre e post s prior) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') :
    ∀ (W : List (SAccess Ty)) (ws : List (Written Ty)) (left : List (SAccess Ty)) {u : Store},
      evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ W →
      (∀ sa ∈ W, sa.kind = .write) →
      writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + left.length) W ws = true →
      d.snapshot ((d.captures pre).accesses + left.length) = some u → Sound d.toRowRun H u →
      (∀ (i : Nat) sa w h, W[i]? = some sa → ws[i]? = some w → w.leaves d.R.tc (some h) = true →
        leftAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + left.length + i) = some h →
        Takes d H pre sa h) →
      ∃ u', d.snapshot ((d.captures pre).accesses + (left ++ W).length) = some u' ∧ Sound d.toRowRun H u'
  | [], _, left, u, _, _, _, at_, sound, _ => ⟨u, by simpa using at_, sound⟩
  | sa :: W, [], _, _, _, loud, held, _, _, _ => by
    simp [RowWrites.held_cons, loud sa (List.mem_cons_self ..)] at held
  | sa :: W, w :: ws, left, u, inside, loud, held, at_, sound, new => by
    obtain ⟨x, count, ev, kind, bef, next, here, held'⟩ :=
      S.write_at inside (loud sa (List.mem_cons_self ..)) held at_
    obtain ⟨h, hh⟩ := advance_leaves x.advance kind
    have now := x.left
    rw [count, hh] at now
    rw [hh] at here
    have after : Sound d.toRowRun H x.after := by
      refine write_sound typed once x (by rw [bef]; exact sound) kind hh ?_
      rcases new 0 sa w h rfl rfl here now with ⟨p, hp, kept, locs, good⟩ | ⟨y, locs, good⟩ | bare
      · obtain ⟨t, ty, addr⟩ := S.place_ty ev hp kept locs kind
        exact .inl ⟨t, addr, good t ty⟩
      · exact .inr (.inl ⟨y, bind_place ev locs, good⟩)
      · exact .inr (.inr bare)
    obtain ⟨u', at', sound'⟩ := writes_sound S typed once W ws (left ++ [sa]) (by simpa using inside)
      (fun z hz => loud z (List.mem_cons_of_mem _ hz)) held' next after fun i sa' w' h' hs hw lv there =>
        new (i + 1) sa' w' h' (by simpa using hs) (by simpa using hw) lv (by
          rw [← there, List.length_append, List.length_singleton]
          congr 1
          omega)
    exact ⟨u', by simpa using at', sound'⟩

/-- An event that reads and then writes keeps the store sound, where each write
leaves what it may, and hands on only handles of the list. -/
theorem event_sound (S : Here d pre e post s prior) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s) {L W : List (SAccess Ty)}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = L ++ W)
    (quiet : RowOwners.NoWrites L) (loud : ∀ sa ∈ W, sa.kind = .write)
    (kept : (Handed d.toRowRun pre e).all (FoundBy d.toRowRun pre e).contains = true)
    (new : Founds d.toRowRun H pre [] L → (∀ p ∈ Handed d.toRowRun pre e, p ∈ H) →
      ∀ (i : Nat) sa w h, W[i]? = some sa →
        (evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
          (d.captures pre).accesses e)[i]? = some w → w.leaves d.R.tc (some h) = true →
        leftAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + L.length + i) = some h →
        Takes d H pre sa h)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') :
    Sound d.toRowRun H u ∧ Founds d.toRowRun H pre [] L ∧ ∀ p ∈ Handed d.toRowRun pre e, p ∈ H := by
  have types := RowShares.boundary_types d S.before.noBegin S.cut
  obtain ⟨u1, at1, sound1, founds⟩ := reads_sound typed once
    (fun x _ => RowShares.access_types d S.before.noBegin x) S.split L [] W quiet (by simpa using inside)
    (by simpa using S.start) sound types
  rw [List.nil_append] at at1
  have handed : ∀ p ∈ Handed d.toRowRun pre e, p ∈ H := fun p hp =>
    founds_all inside loud founds p (List.contains_iff_mem.mp (List.all_eq_true.mp kept p hp))
  have held := S.held
  rw [inside, RowWrites.held_skip quiet] at held
  obtain ⟨u2, at2, sound2⟩ := writes_sound S typed once W _ L inside loud held at1 sound1 (new founds handed)
  obtain rfl := finish cut' inside at2
  exact ⟨sound2, founds, handed⟩

/-- `event_sound` of an event that writes nothing. -/
theorem event_quiet (S : Here d pre e post s prior) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    (none_ : evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
      (d.captures pre).accesses e = [])
    (kept : (Handed d.toRowRun pre e).all (FoundBy d.toRowRun pre e).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') :
    Sound d.toRowRun H u ∧
      Founds d.toRowRun H pre [] (evAccesses d.widths d.context (d.captures pre).input pre.length e) ∧
      ∀ p ∈ Handed d.toRowRun pre e, p ∈ H := by
  refine event_sound S typed once sound (W := []) (List.append_nil _).symm (fun sa hsa kind => ?_)
    (fun _ h => by cases h) kept (fun _ _ i sa w h hi => by simp at hi) cut'
  have len := RowWrites.evWrites_length (kw := d.widths) d.context (d.captures pre).input d.snapshot
    (RowEvent.accesses d.events) pre.length (d.captures pre).accesses e
  rw [none_] at len
  have all := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero len.symm) sa hsa
  exact all (by simp [kind])

theorem at_one {α : Type} {a x : α} {i : Nat} (h : [a][i]? = some x) : i = 0 ∧ x = a := by
  cases i with
  | zero => exact ⟨rfl, (Option.some.inj h).symm⟩
  | succ i => simp at h

theorem at_two {α : Type} {a b x : α} {i : Nat} (h : [a, b][i]? = some x) : i = 0 ∧ x = a ∨ i = 1 ∧ x = b := by
  match i, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
  | i + 2, h => simp at h

/-- A reference variable takes any value: it has no owned type. -/
theorem ref_takes {y : String} {sa : SAccess Ty} (locs : sa.locs = [bindingLoc y])
    (ref : ∃ t, d.b.decl? y = some (t, .ref)) {h : Held} : Takes d H pre sa h := by
  refine .inr (.inl ⟨y, locs, fun T named => ?_⟩)
  obtain ⟨t, hd⟩ := ref
  cases (named.decl d.runs d.body hd).2

/-- A temporary the body does not declare, and no argument's, takes any
value. -/
theorem temp_takes {y : String} {sa : SAccess Ty} (locs : sa.locs = [bindingLoc y]) (none_ : d.b.decl? y = none)
    (ne : ∀ i, y ≠ tempName "arg" i) {h : Held} : Takes d H pre sa h :=
  .inr (.inl ⟨y, locs, fun _ named => absurd named (no_name none_ ne)⟩)

/-! ## A source -/

/-- The value a source gives holds only handles of the list at its
destination's type, where what an operation gives does. -/
theorem source_kept (S : Here d pre e post s prior) (plain : literalsWithoutHandles d.R.prog = true) {src : Src Ty}
    {right : List (SAccess Ty)} (places : ∀ p ∈ src.places, p ∈ e.places)
    (operands : ∀ l ∈ src.leaves, l ∈ e.operands)
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e =
      src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ right)
    (clean : (useLeaves d.context (d.captures pre).input src.leaves).2 = [])
    (founds : Founds d.toRowRun H pre []
      (src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input)))
    {t : Ty} {w : Held} (typed : srcTyped d.R.tc d.b t src = true)
    (gives : srcGives d.R.tc src (leafValues d.widths d.context (d.captures pre).input d.snapshot
      (RowEvent.accesses d.events) (d.captures pre).accesses src.leaves) w = true)
    (given : ∀ u ls, src = .op u ls → GoodHeld d.R.tc H t w) : GoodHeld d.R.tc H t w := by
  obtain ⟨_, _, _, len, good⟩ := S.leaves_step src.leaves S.mid (left := []) (right := right) (rs := [])
    (fun l hl p m eq => places p (src_places l hl p m eq)) (by simpa using inside) (by simpa using S.start) clean
  have founds : Founds d.toRowRun H pre []
      (src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ []) := by simpa using founds
  refine source_good typed gives len (fun i v h hl hv => (good i _ h hl hv).1 v rfl)
    (fun i v hl => lit_bare S plain (operands _ (List.mem_of_getElem? hl))) (fun i l h u hl hv ty => ?_) given
  refine ⟨(good i l (some h) hl hv).2 h u rfl ty, leaves_found src.leaves founds i l h u hl hv (fun v eq => ?_) ty⟩
  subst eq
  exact lit_bare S plain (operands _ (List.mem_of_getElem? hl))

/-- What an operation's value holds is handed on. -/
theorem op_given {n k len : Nat} {t : Ty} {h : Held}
    (handed : ∀ p ∈ ((leftAt d.snapshot (RowEvent.accesses d.events) (n + len - 1)).map
      (·.typedHandles d.R.tc t)).getD [], p ∈ H)
    (size : len = k + 1) (at_ : leftAt d.snapshot (RowEvent.accesses d.events) (n + k) = some h) :
    GoodHeld d.R.tc H t h := by
  intro o q mem
  refine handed (o, q) ?_
  rw [show n + len - 1 = n + k by omega, at_]
  exact mem

theorem init_kept {x : String} {src : Src Ty} (S : Here d pre (.init x src) post s prior)
    (plain : literalsWithoutHandles d.R.prog = true) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    (kept : (Handed d.toRowRun pre (.init x src)).all (FoundBy d.toRowRun pre (.init x src)).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.init x src]) u prior') :
    Sound d.toRowRun H u := by
  have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.init x src) =
      src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ [bindWrite x] := rfl
  refine (event_sound S typed once sound inside (RowWrites.noWrites_leaves _ _ _)
    (fun sa h => by rw [List.mem_singleton.mp h]; rfl) kept (fun founds handed i sa w h hi hw lv at_ => ?_) cut').1
  obtain ⟨rfl, rfl⟩ := at_one hi
  obtain ⟨_, rfl⟩ := at_one hw
  obtain ⟨t, hd⟩ := RowEditEvents.isOwn_decl ((RowEditEvents.ev_facts d S.split).own x (List.mem_singleton.mpr rfl))
  refine .inr (.inl ⟨x, rfl, fun T named => ?_⟩)
  obtain rfl := (named.decl d.runs d.body hd).1
  have st := S.typed
  have hd' : d.b.decl? x = some (T, .own) := hd
  simp only [evTyped, hd'] at st
  refine source_kept S plain (fun p hp => hp) (fun l hl => hl) inside S.clean founds st lv fun q ls eq => ?_
  subst eq
  obtain rfl : q = T := by simpa [srcTyped] using st
  exact op_given handed (by rw [inside, List.length_append, List.length_singleton]) at_

/-! ## An assignment -/

theorem assign_takes {p : RPlace Ty} {src : Src Ty} (S : Here d pre (.assign p src) post s prior)
    (plain : literalsWithoutHandles d.R.prog = true) {right : List (SAccess Ty)} {k : Nat}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.assign p src) =
      src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++ right)
    (size : (evAccesses d.widths d.context (d.captures pre).input pre.length (.assign p src)).length = k + 1)
    (founds : Founds d.toRowRun H pre []
      (src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input)))
    (handed : ∀ q ∈ Handed d.toRowRun pre (.assign p src), q ∈ H) {h : Held}
    (gives : srcGives d.R.tc src (leafValues d.widths d.context (d.captures pre).input d.snapshot
      (RowEvent.accesses d.events) (d.captures pre).accesses src.leaves) h = true)
    (at_ : leftAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + k) = some h) :
    Takes d H pre ⟨.write, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p, none⟩
      h := by
  have clean := (RowEditEvents.assign_shape d.context _ p src S.clean).1
  obtain ⟨_, M1, _, _⟩ := S.source_step src (fun q hq => List.mem_cons_of_mem _ hq) inside clean
  refine .inl ⟨p, rfl, (RowEditEvents.ev_facts d S.split).keptAssign p src rfl, M1.res p, fun t ty => ?_⟩
  have st := S.typed
  simp only [evTyped, ty, Bool.and_eq_true] at st
  refine source_kept S plain (fun q hq => List.mem_cons_of_mem _ hq) (fun l hl => hl) inside clean founds st.2 gives
    fun q ls eq => ?_
  subst eq
  obtain rfl : q = t := by simpa [srcTyped] using st.2
  exact op_given handed size at_

theorem assign_kept {p : RPlace Ty} {src : Src Ty} (S : Here d pre (.assign p src) post s prior)
    (plain : literalsWithoutHandles d.R.prog = true) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    (kept : (Handed d.toRowRun pre (.assign p src)).all (FoundBy d.toRowRun pre (.assign p src)).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.assign p src]) u prior') :
    Sound d.toRowRun H u := by
  have quiet : RowOwners.NoWrites (src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++
      resolveAccesses d.widths d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p) :=
    RowOwners.noWrites_append.mpr ⟨RowWrites.noWrites_leaves _ _ _, RowOwners.noWrites_resolve _ _ _⟩
  cases hj : targetJudgment d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p with
  | rejected r => exact absurd hj ((RowOwners.assign_after S.clean).2.1 r)
  | reinit x =>
    have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.assign p src) =
        (src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++
          resolveAccesses d.widths d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p) ++
            [⟨.write, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p, none⟩] := by
      simp [evAccesses, hj]
    refine (event_sound S typed once sound inside quiet
      (fun sa h => by rw [List.mem_singleton.mp h]) kept (fun founds handed i sa w h hi hw lv at_ => ?_) cut').1
    simp only [evWrites, hj, List.nil_append] at hw
    obtain ⟨rfl, rfl⟩ := at_one hi
    obtain ⟨_, rfl⟩ := at_one hw
    exact assign_takes S plain (inside.trans (List.append_assoc ..))
      (by rw [inside, List.length_append, List.length_singleton]) founds.left handed lv at_
  | displaces =>
    have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.assign p src) =
        ((src.leaves.flatMap (leafAccesses d.widths d.context (d.captures pre).input) ++
          resolveAccesses d.widths d.context (useLeaves d.context (d.captures pre).input src.leaves).1 p) ++
            [⟨.read, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p, none⟩]) ++
          [bindWrite (tempName "old" pre.length),
            ⟨.write, resolve (useLeaves d.context (d.captures pre).input src.leaves).1 p, false, some p, none⟩] := by
      simp [evAccesses, hj, bindWrite]
    refine (event_sound S typed once sound inside
      (RowOwners.noWrites_append.mpr ⟨quiet, fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact fun h => nomatch h⟩)
      (fun sa h => by
        rcases List.mem_cons.mp h with rfl | h
        · rfl
        · rw [List.mem_singleton.mp h]) kept (fun founds handed i sa w h hi hw lv at_ => ?_) cut').1
    simp only [evWrites, hj, List.cons_append, List.nil_append] at hw
    rcases at_two hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact temp_takes rfl ((RowEditEvents.ev_facts d S.split).machine _ (WholeNames.machineName_tempName _ _))
        (ReleaseOwners.apart_from_parameters (.inr (.inl ⟨_, rfl⟩))).2
    · rcases at_two hw with ⟨no, _⟩ | ⟨_, rfl⟩
      · cases no
      · rw [Nat.add_assoc] at at_
        refine assign_takes S plain ((inside.trans (List.append_assoc ..)).trans (List.append_assoc ..)) ?_
          founds.left.left handed lv at_
        rw [inside, List.length_append]
        rfl

/-! ## An exchange -/

theorem swap_kept {p q : RPlace Ty} (S : Here d pre (.swap p q) post s prior) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    (kept : (Handed d.toRowRun pre (.swap p q)).all (FoundBy d.toRowRun pre (.swap p q)).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.swap p q]) u prior') :
    Sound d.toRowRun H u := by
  have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.swap p q) =
      ((resolveAccesses d.widths d.context (d.captures pre).input p ++
        resolveAccesses d.widths d.context (d.captures pre).input q) ++
        [⟨.read, resolve (d.captures pre).input p, false, some p, none⟩,
          ⟨.read, resolve (d.captures pre).input q, false, some q, none⟩]) ++
        [⟨.write, resolve (d.captures pre).input p, false, some p, none⟩,
          ⟨.write, resolve (d.captures pre).input q, false, some q, none⟩] := by
    simp [evAccesses]
  have size := congrArg List.length inside
  rw [List.length_append, List.length_cons, List.length_singleton] at size
  have facts := (RowEditEvents.ev_facts d S.split).keptSwap p q rfl
  have quiet : RowOwners.NoWrites ((resolveAccesses d.widths d.context (d.captures pre).input p ++
        resolveAccesses d.widths d.context (d.captures pre).input q) ++
        [(⟨.read, resolve (d.captures pre).input p, false, some p, none⟩ : SAccess Ty),
          ⟨.read, resolve (d.captures pre).input q, false, some q, none⟩]) := by
    refine RowOwners.noWrites_append.mpr
      ⟨RowOwners.noWrites_append.mpr ⟨RowOwners.noWrites_resolve _ _ _, RowOwners.noWrites_resolve _ _ _⟩, ?_⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact fun h => nomatch h
  have same : ∀ t, d.b.placeTy d.R.tc p = some t ↔ d.b.placeTy d.R.tc q = some t := by
    have st := S.typed
    simp only [evTyped] at st
    split at st
    · rename_i a b hp hq
      rw [hp, hq, beq_iff_eq.mp st]
      exact fun _ => Iff.rfl
    · cases st
  refine (event_sound S typed once sound inside quiet
    (fun sa h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl) kept (fun founds _ i sa w h hi hw lv _ => ?_) cut').1
  generalize resolveAccesses d.widths d.context (d.captures pre).input p ++
    resolveAccesses d.widths d.context (d.captures pre).input q = L at founds size
  rw [List.length_append, List.length_cons, List.length_singleton] at size
  have reads := founds.right
  have lands : ∀ (n k : Nat), (d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.swap p q)).length - n =
        (d.captures pre).accesses + ([] ++ L).length + k →
      ∀ {g : Held}, (Written.value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
        (evAccesses d.widths d.context (d.captures pre).input pre.length (.swap p q)).length - n)) :
          Written Ty).leaves d.R.tc (some g) = true →
      foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + ([] ++ L).length + k) = some g := by
    intro n k eq g lv
    rw [eq] at lv
    simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at lv
    exact lv.2.symm
  have hw' : [Written.value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
        (evAccesses d.widths d.context (d.captures pre).input pre.length (.swap p q)).length - 3)),
      Written.value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
        (evAccesses d.widths d.context (d.captures pre).input pre.length (.swap p q)).length - 4))][i]? =
      some w := hw
  rcases at_two hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases at_two hw' with ⟨_, rfl⟩ | ⟨no, _⟩
    · exact .inl ⟨p, rfl, facts.1, rfl, fun t ty => reads 1 _ rfl q t h rfl ((same t).mp ty)
        (lands 3 1 (by rw [size, List.nil_append]; omega) lv)⟩
    · cases no
  · rcases at_two hw' with ⟨no, _⟩ | ⟨_, rfl⟩
    · cases no
    · exact .inl ⟨q, rfl, facts.2, rfl, fun t ty => reads 0 _ rfl p t h rfl ((same t).mpr ty)
        (lands 4 0 (by rw [size, List.nil_append]; omega) lv)⟩

/-! ## An end take -/

theorem pop_kept {p : RPlace Ty} {dest : String} (S : Here d pre (.pop p dest) post s prior) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    (kept : (Handed d.toRowRun pre (.pop p dest)).all (FoundBy d.toRowRun pre (.pop p dest)).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.pop p dest]) u prior') :
    Sound d.toRowRun H u := by
  have st := S.typed
  simp only [evTyped] at st
  split at st
  rotate_left
  · cases st
  rename_i t ty
  rw [Bool.and_eq_true] at st
  obtain ⟨_, st⟩ := st
  obtain ⟨tx, hdest, elemT⟩ : ∃ tx, d.b.decl? dest = some (tx, .own) ∧ d.R.tc.elem t = some tx := by
    split at st
    · rename_i tx hd
      exact ⟨tx, hd, beq_iff_eq.mp st⟩
    · cases st
  have ty' : d.context.body.placeTy d.context.tc p = some t := ty
  have inside : evAccesses d.widths d.context (d.captures pre).input pre.length (.pop p dest) =
      (resolveAccesses d.widths d.context (d.captures pre).input p ++
        [wordRead (resolve (d.captures pre).input p) p Layout.len,
          wordRead (resolve (d.captures pre).input p) p Layout.head,
          wordRead (resolve (d.captures pre).input p) p Layout.cap,
          ⟨.consume, (resolve (d.captures pre).input p).map (·.extend [.part t .last]), false,
            some (p.extend [.part t .last]), none⟩]) ++
        [⟨.write, (resolve (d.captures pre).input p).map (·.extend [.measure Layout.len]), false,
          some (p.extend [.measure Layout.len]), none⟩, bindWrite dest] := by
    simp only [evAccesses, ty', Option.map_some, List.append_assoc]
    rfl
  have size := congrArg List.length inside
  rw [List.length_append, List.length_append] at size
  simp only [List.length_cons, List.length_nil] at size
  have quiet : RowOwners.NoWrites (resolveAccesses d.widths d.context (d.captures pre).input p ++
        [wordRead (resolve (d.captures pre).input p) p Layout.len,
          wordRead (resolve (d.captures pre).input p) p Layout.head,
          wordRead (resolve (d.captures pre).input p) p Layout.cap,
          (⟨.consume, (resolve (d.captures pre).input p).map (·.extend [.part t .last]), false,
            some (p.extend [.part t .last]), none⟩ : SAccess Ty)]) := by
    refine RowOwners.noWrites_append.mpr ⟨RowOwners.noWrites_resolve _ _ _, fun z hz => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [wordRead]
  refine (event_sound S typed once sound inside quiet
    (fun sa h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl) kept (fun founds _ i sa w h hi hw lv _ => ?_) cut').1
  have hw' : [Written.value (heldPred (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
        (evAccesses d.widths d.context (d.captures pre).input pre.length (.pop p dest)).length - 6))),
      Written.value (foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
        (evAccesses d.widths d.context (d.captures pre).input pre.length (.pop p dest)).length - 3))][i]? =
      some w := hw
  rcases at_two hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases at_two hw' with ⟨_, rfl⟩ | ⟨no, _⟩
    · refine .inr (.inr fun v eq => ?_)
      subst eq
      simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at lv
      have eq := lv.2.symm
      unfold heldPred at eq
      split at eq
      · obtain rfl := Held.owned.inj (Option.some.inj eq)
        exact bare_of_handles (by simp [Owned.handles])
      · cases eq
    · cases no
  · rcases at_two hw' with ⟨no, _⟩ | ⟨_, rfl⟩
    · cases no
    · refine .inr (.inl ⟨dest, rfl, fun T named => ?_⟩)
      obtain rfl := (named.decl d.runs d.body hdest).1
      simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at lv
      refine founds.right 3 _ rfl _ T h rfl (OccupiedSlots.append_type ty elemT) ?_
      rw [lv.2, size]
      congr 1

/-! ## A selection and a destructuring -/

theorem arm_kept (S : Here d pre e post s prior) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    {l : Leaf Ty} {v : Option Nat} {bs : List (String × Nat)} {cov : List Nat}
    (places : ∀ p m, l = .use p m → p ∈ e.places) (operands : e.operands = [l])
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e =
      leafAccesses d.widths d.context (d.captures pre).input l ++ (bs.map (fun b => bindWrite b.1) ++
        (if l.consumes then cov else []).map fun i => bindWrite (coverName pre.length i)))
    (entries : evWrites d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events) pre.length
      (d.captures pre).accesses e =
      bs.map (fun b => Written.value (heldPart (leafValue d.widths d.context (d.captures pre).input d.snapshot
        (RowEvent.accesses d.events) (d.captures pre).accesses l) b.2)) ++
        (if l.consumes then cov else []).map fun i => Written.value (heldPart (leafValue d.widths d.context
          (d.captures pre).input d.snapshot (RowEvent.accesses d.events) (d.captures pre).accesses l) i))
    (clean : (useLeaf d.context (d.captures pre).input l).2 = [])
    (arm : armFieldsTyped d.R.tc d.b l v bs cov = true)
    (variant : ∀ n w, v = some n → leafValue d.widths d.context (d.captures pre).input d.snapshot
      (RowEvent.accesses d.events) (d.captures pre).accesses l = some (.owned w) → ∃ hp ps, w = .agg hp n ps)
    (kept : (Handed d.toRowRun pre e).all (FoundBy d.toRowRun pre e).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') : Sound d.toRowRun H u := by
  obtain ⟨_, _, _, fits⟩ := S.use_step S.mid (left := []) l places inside (by simpa using S.start) clean
  refine (event_sound S typed once sound inside (RowOwners.noWrites_leaf _ _ _) (fun sa h => ?_) kept
    (fun founds _ i sa w h hi hw lv _ => ?_) cut').1
  · rcases List.mem_append.mp h with h | h <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
  rw [entries] at hw
  by_cases less : i < bs.length
  rotate_left
  · rw [List.getElem?_append_right (by simpa using less), List.getElem?_map] at hi
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact temp_takes rfl ((RowEditEvents.ev_facts d S.split).machine _ (WholeNames.machineName_coverName _ _))
      (ReleaseOwners.apart_from_parameters (.inr (.inr ⟨_, _, rfl⟩))).2
  rw [List.getElem?_append_left (by simpa using less), List.getElem?_map] at hi hw
  obtain ⟨⟨x, k⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
  rw [hx] at hw
  obtain rfl := Option.some.inj hw
  cases l with
  | lit v => simp [armFieldsTyped] at arm
  | use q um =>
    obtain ⟨T, hT⟩ : ∃ T, d.b.placeTy d.R.tc q = some T := by
      cases h : d.b.placeTy d.R.tc q with
      | none => simp [armFieldsTyped, h] at arm
      | some T => exact ⟨T, rfl⟩
    simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at lv
    have part := lv.2
    cases op : leafValue d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
        (d.captures pre).accesses (.use q um) with
    | none =>
      rw [op] at part
      exact nomatch (show some h = none from part)
    | some g =>
      have leafTy : leafTyped d.R.tc d.b T (.use q um) = true := by simp [leafTyped, hT]
      have good : GoodHeld d.R.tc H T g :=
        leaf_found (l := .use q um) (left := []) (more := []) (by simpa using founds) (fun _ eq => nomatch eq) op leafTy
      obtain ⟨o, m, rfl, fit⟩ := fits.2 g T op leafTy
      obtain ⟨t, hd, holds⟩ := arm_good arm hT ⟨m, fit⟩ (fun n eq => variant n o eq op)
        (List.mem_of_getElem? hx) good
      refine .inr (.inl ⟨x, rfl, fun U named => ?_⟩)
      obtain rfl := (named.decl d.runs d.body hd).1
      rw [op] at part
      obtain ⟨w, at_, eq⟩ := Option.map_eq_some_iff.mp (show (o.at? [k]).map Held.owned = some h from part.symm)
      subst eq
      exact holds w at_

/-! ## A self-tail call -/

theorem tail_kept {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)} {dest : Option String}
    (S : Here d pre (.call fn args writes dest true) post s prior) (typed : Typed d.R H d.m)
    (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    (kept : (Handed d.toRowRun pre (.call fn args writes dest true)).all
      (FoundBy d.toRowRun pre (.call fn args writes dest true)).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [.call fn args writes dest true]) u prior') :
    Sound d.toRowRun H u := by
  have inside := RowTail.call_accesses (kw := d.widths) d.context (d.captures pre).input pre.length fn args writes dest
  have same : fn = d.fn := by
    have st := S.typed
    simp only [evTyped] at st
    split at st
    · simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at st
      exact st.1.2
    · cases st
  have size := congrArg List.length inside
  rw [List.length_append, List.length_map, List.length_range] at size
  refine (event_sound S typed once sound inside (RowOwners.noWrites_args _ _ args)
    (fun sa h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl) kept
    (fun _ handed i sa w h hi _ _ at_ => ?_) cut').1
  rw [List.getElem?_map] at hi
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨less, eq⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.length_range] at less
  rw [List.getElem_range] at eq
  subst eq
  refine .inr (.inl ⟨tempName "arg" i, rfl, fun T named => ?_⟩)
  rcases named with ⟨b, body, decl⟩ | ⟨k, eq, par⟩
  · obtain rfl := Option.some.inj (d.body.symm.trans body)
    exact absurd decl (machine_none (WholeNames.machineName_tempName _ _))
  obtain rfl := ReleaseOwners.arg_inj eq
  intro o q mem
  refine handed (o, q) (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr less, ?_⟩)
  have at' : leftAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses +
      (evAccesses d.widths d.context (d.captures pre).input pre.length (.call fn args writes dest true)).length -
        args.length + i) = some h := by
    rw [← at_, size]
    congr 1
    omega
  subst same
  simp only [par, at']
  exact mem

/-! ## Every event -/

/-- An event of a node that begins no statement and transfers nothing keeps the
store sound. -/
theorem event_kept (S : Here d pre e post s prior) (plain : literalsWithoutHandles d.R.prog = true)
    (typed : Typed d.R H d.m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') (sound : Sound d.toRowRun H s)
    (kept : (Handed d.toRowRun pre e).all (FoundBy d.toRowRun pre e).contains = true)
    {u : Store} {prior' : List RowEvent} (cut' : d.boundary (pre ++ [e]) u prior') : Sound d.toRowRun H u := by
  have refs := (RowEditEvents.ev_facts d S.split).refs
  cases e with
  | init x src => exact init_kept S plain typed once sound kept cut'
  | assign p src => exact assign_kept S plain typed once sound kept cut'
  | swap p q => exact swap_kept S typed once sound kept cut'
  | pop p dest => exact pop_kept S typed once sound kept cut'
  | select l v bs cov =>
    refine arm_kept S typed once sound (l := l) (v := some v) (bs := bs) (cov := cov) ?_ rfl ?_ ?_
      (RowEditEvents.select_shape _ _ _ _ _ _ S.clean).1 S.typed ?_ kept cut'
    · intro p m eq
      subst eq
      exact List.mem_singleton.mpr rfl
    · cases hc : l.consumes <;>
        (simp only [evAccesses, hc, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.map_nil] <;> rfl)
    · cases hc : l.consumes <;>
        (simp only [evWrites, hc, Bool.false_eq_true, ↓reduceIte, List.map_nil] <;> rfl)
    · intro n w eq hw
      obtain rfl := Option.some.inj eq
      have h := (d.toRowRun.event_writes S.split).1
      simp only [variantHeld, hw] at h
      cases w with
      | agg hp tag ps =>
        have h' : (tag == v) = true := h
        obtain rfl := beq_iff_eq.mp h'
        exact ⟨hp, ps, rfl⟩
      | _ => simp at h
  | destructure l bs cov =>
    refine arm_kept S typed once sound (l := l) (v := none) (bs := bs) (cov := cov) ?_ rfl ?_ ?_
      (RowEditEvents.destructure_shape _ _ _ _ _ S.clean).1 S.typed (fun n w eq => by cases eq) kept cut'
    · intro p m eq
      subst eq
      exact List.mem_singleton.mpr rfl
    · cases hc : l.consumes <;>
        (simp only [evAccesses, hc, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.map_nil] <;> rfl)
    · cases hc : l.consumes <;>
        (simp only [evWrites, hc, Bool.false_eq_true, ↓reduceIte, List.map_nil] <;> rfl)
  | call fn args writes dest tail =>
    cases tail with
    | true => exact tail_kept S typed once sound kept cut'
    | false => exact (event_quiet S typed once sound rfl kept cut').1
  | formRef r p =>
    refine (event_sound S typed once sound
      (L := resolveAccesses d.widths d.context (d.captures pre).input p) (W := [bindWrite r]) rfl
      (RowOwners.noWrites_resolve _ _ _)
      (fun sa h => by rw [List.mem_singleton.mp h]; rfl) kept (fun _ _ i sa w h hi _ _ _ => ?_) cut').1
    obtain ⟨_, rfl⟩ := at_one hi
    exact ref_takes rfl (refs r (List.mem_singleton.mpr rfl))
  | formEntries r m ks i =>
    refine (event_sound S typed once sound (L := (resolveAccesses d.widths d.context (d.captures pre).input m ++
        resolveAccesses d.widths d.context (d.captures pre).input ks) ++
        [⟨.read, resolve (d.captures pre).input ks, false, some ks, none⟩]) (W := [bindWrite r])
      (by simp [evAccesses, bindWrite])
      (RowOwners.noWrites_append.mpr ⟨RowOwners.noWrites_append.mpr
        ⟨RowOwners.noWrites_resolve _ _ _, RowOwners.noWrites_resolve _ _ _⟩, fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact fun h => nomatch h⟩)
      (fun sa h => by rw [List.mem_singleton.mp h]; rfl) kept (fun _ _ i sa w h hi _ _ _ => ?_) cut').1
    obtain ⟨_, rfl⟩ := at_one hi
    exact ref_takes rfl (refs r (List.mem_singleton.mpr rfl))
  | formRange r b lo hi =>
    have st := S.typed
    simp only [evTyped] at st
    split at st
    rotate_left
    · cases st
    rename_i t tb _ ht
    have ht' : d.context.body.placeTy d.context.tc b = some tb := ht
    refine (event_sound S typed once sound (W := [bindWrite r])
      (L := resolveAccesses d.widths d.context (d.captures pre).input (b.extend [.range tb lo hi]))
      (by simp only [evAccesses, ht']; rfl) (RowOwners.noWrites_resolve _ _ _)
      (fun sa h => by rw [List.mem_singleton.mp h]; rfl) kept (fun _ _ i sa w h hi _ _ _ => ?_) cut').1
    obtain ⟨_, rfl⟩ := at_one hi
    exact ref_takes rfl (refs r (List.mem_singleton.mpr rfl))
  | selectRef p v bs =>
    refine (event_sound S typed once sound
      (L := resolveAccesses d.widths d.context (d.captures pre).input p) (W := bs.map fun b => bindWrite b.1) rfl
      (RowOwners.noWrites_resolve _ _ _)
      (fun sa h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl) kept (fun _ _ i sa w h hi _ _ _ => ?_) cut').1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hi)
    exact ref_takes rfl (refs b.1 (List.mem_map_of_mem hb))
  | atomicBegin x h g =>
    have no := List.any_eq_false.mp S.before.noBegin _ S.mem
    exact (no rfl).elim
  | transfer fn n =>
    have no := List.any_eq_false.mp d.ordinary _ S.mem
    exact (no rfl).elim
  | decide h claim =>
    cases claim with
    | false => exact (event_quiet S typed once sound rfl kept cut').1
    | true =>
      refine (event_sound S typed once sound
        (L := resolveAccesses d.widths d.context (d.captures pre).input h ++
          [⟨.read, resolve (d.captures pre).input h, false, some h, none⟩])
        (W := [⟨.write, [], false, none, some (.word h true)⟩]) (by simp [evAccesses])
        (RowOwners.noWrites_append.mpr ⟨RowOwners.noWrites_resolve _ _ _, fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact fun h => nomatch h⟩)
        (fun sa h => by
          cases List.mem_singleton.mp h
          rfl) kept (fun _ _ i sa w v hi hw leaves _ => ?_) cut').1
      obtain ⟨rfl, rfl⟩ := at_one hi
      obtain rfl : Written.word (d.context.body.wordTy d.context.tc h) = w := by simpa [evWrites] using hw
      -- what a claim leaves in the word holds no handle
      refine .inr (.inr fun u eq => ?_)
      subst eq
      simp only [Written.leaves, Bool.and_eq_true, Bool.not_eq_true'] at leaves
      exact bare_of_handles (HandleCount.no_handles leaves.2)
  | close x y =>
    refine (event_sound S typed once sound (L := []) (W := [bindWrite x]) rfl (fun _ h => by cases h)
      (fun sa h => by rw [List.mem_singleton.mp h]; rfl) kept (fun _ _ i sa w h _ hw lv _ => ?_) cut').1
    refine .inr (.inr fun v eq => ?_)
    have hw' : [(Written.value (some (.owned (.agg false 0 .nil))) : Written Ty)][i]? = some w := hw
    obtain ⟨_, rfl⟩ := at_one hw'
    subst eq
    simp only [Written.leaves, Bool.and_eq_true, beq_iff_eq] at lv
    obtain rfl := Held.owned.inj (Option.some.inj lv.2)
    exact bare_of_handles (by simp [Owned.handles, Parts.handles])
  | _ => exact (event_quiet S typed once sound rfl kept cut').1

end HandleTypes
end Kernel
