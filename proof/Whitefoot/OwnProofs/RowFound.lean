module

public import Whitefoot.OwnProofs.RowShape
public import Whitefoot.OwnProofs.SourceHandles
public import Whitefoot.OwnProofs.TypedRoots
public import Whitefoot.OwnProofs.WaitingKept

/-!
# The typed handles a row finds and writes

`Sound d H u` says that below every root with a type, and below the constants,
the store `u` of a row holds only handles of the list `H`, at their types. The
store on entry is sound (`sound_start`). An access that does not write finds at
a written place of a type only handles of the list, at their types
(`found_good`), and leaves a sound store (`reads_sound`); a write leaves one
where the value it leaves holds only handles of the list at the type of its
place (`write_sound`). Nothing here asks the running frame's agreement.
-/

@[expose] public section


namespace Kernel
namespace HandleTypes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowRun C P Ty} {H : List (ObjId × ObjKind × Ty)}

/-- The types of the roots a row reads and writes at: a frame's binding's, a
state's of the list, and a constant's, which may be any. -/
def Known (d : RowRun C P Ty) (H : List (ObjId × ObjKind × Ty)) (r : Root) (T : Ty) : Prop :=
  TypedRoot d.R H d.m.strands r T ∨ ∃ c, r = .constant c

/-- Below every root with a type the store holds only handles of the list, at
their types. -/
def Sound (d : RowRun C P Ty) (H : List (ObjId × ObjKind × Ty)) (u : Store) : Prop :=
  ∀ r T, Known d H r T → Good d.R.tc H u r T

theorem strand_mem (d : RowRun C P Ty) : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1

omit [Code C P] [DecidableEq Ty] in
/-- The type a stack gives a binding is its frame's function's declaration, or
the one its caller gives a binding of the entry's caller. -/
theorem root_decl {R : SeqRun C P Ty} {st : Strand P} {a : ActId} {x : String} {T : Ty} {u : Store}
    (h : R.rootTy st.frames u (.binding a x) = some T) :
    (∃ g ∈ st.frames, g.act = a ∧ ∃ fn k b, R.nodeOf g.point = some (fn, k) ∧ R.prog[fn]? = some b ∧
      b.decl? x = some (T, .own)) ∨ R.nodeOf.callerTy (.binding a x) = some T := by
  simp only [SeqRun.rootTy, stackRootTy] at h
  split at h
  · rename_i g found
    split at h
    · rename_i t decl
      obtain ⟨b, some_, decl⟩ := Option.bind_eq_some_iff.mp decl
      obtain ⟨⟨fn, k⟩, point, body⟩ := Option.bind_eq_some_iff.mp some_
      rw [Option.some.inj h] at decl
      exact .inl ⟨g, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, fn, k, b, point, body, decl⟩
    · cases h
  · exact .inr h

omit [Code C P] in
/-- A root with a type on a strand's stack has that type in the machine, but a
constant's. -/
theorem root_known {R : SeqRun C P Ty} {m : Machine P} {st : Strand P} (mem : st ∈ m.strands) (typed : Typed R H m)
    {r : Root} {T : Ty} (h : R.rootTy st.frames m.store r = some T) :
    TypedRoot R H m.strands r T ∨ ∃ c, r = .constant c := by
  cases r with
  | binding a x =>
    rcases root_decl h with ⟨g, hg, act, fn, k, b, point, body, decl⟩ | outer
    · exact .inl (.inl ⟨st, mem, g, hg, act, fn, k, point, b, body, decl⟩)
    · exact .inl (.inr outer)
  | state o =>
    have names := WaitingKept.named_binder (R := R) mem (fun _ inside => inside) h
    obtain ⟨t, eq, listed⟩ := typed.binders o _ names
    obtain rfl := (Prod.mk.inj (Option.some.inj eq)).1
    exact .inl listed
  | constant c => exact .inr ⟨c, rfl⟩
  | word _ => simp [SeqRun.rootTy, stackRootTy] at h
  | frozen _ => simp [SeqRun.rootTy, stackRootTy] at h

/-- A root with a type on the row's stack is known at that type. -/
theorem known_of (typed : Typed d.R H d.m) {r : Root} {T : Ty}
    (h : d.R.rootTy d.st.frames d.m.store r = some T) : Known d H r T :=
  root_known (strand_mem d) typed h

/-- So is a root with a type a written place is judged at, a frozen value's
with them [SHARE-1]. -/
theorem known_after (typed : Typed d.R H d.m) {u : Store}
    (types : d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames d.m.store) (sound : Sound d H u)
    {prior : List RowEvent} {p : RPlace Ty} {r : Root} {T : Ty} (h : d.typesAfter u prior p r = some T) :
    Known d H r T := by
  cases nf : r.isFrozen with
  | false =>
    rw [d.typesAfter_of nf, types] at h
    exact known_of typed h
  | true =>
    cases r with
    | frozen o =>
      refine .inl ((reach_listed (fun _ => True) (rt := d.R.rootTy d.st.frames u)
        (fun r t root => sound r t (known_of typed (by rw [← types]; exact root)))
        (fun x t listed => sound _ t (.inl listed)) (fun _ _ _ => trivial) h).1)
    | _ => cases nf
omit [Code C P] [DecidableEq Ty] in
/-- Below a root that is no binding and no object's the store holds no
handle. -/
theorem constant_bare {R : SeqRun C P Ty} {m : Machine P} (registry : HandleMoves.Registry m) {r : Root} {T : Ty}
    (constant : ∃ c, r = .constant c) : Good R.tc H m.store r T := by
  obtain ⟨c, rfl⟩ := constant
  refine good_root fun v here => ?_
  rcases registry.plain _ v here with ⟨_, _, eq⟩ | ⟨k, _, eq⟩ | empty
  · cases eq
  · cases k <;> cases eq
  · cases v with
    | owned v => exact (bare_of_handles empty).good
    | _ => exact goodHeld_plain fun _ eq => nomatch eq

theorem sound_start (registry : HandleMoves.Registry d.m) (typed : Typed d.R H d.m) : Sound d H d.m.store := by
  intro r T known
  rcases known with root | ⟨c, rfl⟩
  · exact typed.roots r T root
  · exact constant_bare registry ⟨c, rfl⟩

/-- A root that is no constant is known at one type. -/
theorem known_same (typed : Typed d.R H d.m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') {r : Root}
    {T T' : Ty} (h : d.R.rootTy d.st.frames d.m.store r = some T') (known : Known d H r T)
    (nc : ∀ c, r ≠ .constant c) : T = T' := by
  rcases known with root | ⟨c, eq⟩
  rotate_left
  · exact absurd eq (nc c)
  cases r with
  | binding a x =>
    rcases root_decl h with ⟨g, hg, act, fn, k, b, point, body, decl⟩ | outer <;>
      rcases root with ⟨y, hy, c, hc, act', fn', k', point', named⟩ | outer'
    · obtain ⟨_, rfl⟩ := ExitActs.frames_unique d.reached (strand_mem d) hy hg hc (act.trans act'.symm)
      rw [point] at point'
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj point')
      exact (named.decl body decl).1
    · rw [← act, StackOrder.callerTy_none d.reached (strand_mem d) hg x] at outer'
      cases outer'
    · rw [← act', StackOrder.callerTy_none d.reached hy hc x] at outer
      cases outer
    · exact Option.some.inj (outer'.symm.trans outer)
  | state o =>
    rcases known_of typed h with mem | ⟨_, eq⟩
    · exact (Prod.mk.inj (once o _ _ root mem)).2
    · cases eq
  | constant c => exact (nc c rfl).elim
  | word _ => simp [SeqRun.rootTy, stackRootTy] at h
  | frozen _ => simp [SeqRun.rootTy, stackRootTy] at h

/-- What a binding of the running activation is known at its function gives it. -/
theorem known_bind {y : String} {T : Ty} (known : Known d H (.binding d.f.act y) T) : Named d.R d.fn y T := by
  rcases known with (⟨z, hz, c, hc, act, fn, k, point, named⟩ | outer) | ⟨_, eq⟩
  · obtain ⟨_, rfl⟩ := ExitActs.frames_unique d.reached hz (strand_mem d) hc (RowShares.frame_mem d) act
    rw [d.point] at point
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj point)
    exact named
  · rw [StackOrder.callerTy_none d.reached (strand_mem d) (RowShares.frame_mem d) y] at outer
    cases outer
  · cases eq

theorem run_lawful (d : RowRun C P Ty) : LawfulCells d.R.tc := by
  have all := d.reached.1
  unfold SeqRun.RealizesOn at all
  exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## One access -/

/-- An access that finds a value at a written place of a type finds only
handles of the list, at their types. -/
theorem found_good (typed : Typed d.R H d.m) (x : RowAccess d) {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty}
    (ev : x.atEvent pre e sa) (types : d.R.rootTy d.st.frames x.before = d.R.rootTy d.st.frames d.m.store)
    (sound : Sound d H x.before) {p : RPlace Ty} {t : Ty} (hp : sa.place = some p)
    (ty : d.b.placeTy d.R.tc p = some t) {h : Held} (get : x.before.get? x.access.place = some h) :
    GoodHeld d.R.tc H t h := by
  obtain ⟨_, _, _, operand⟩ := x.positions.2 _ _ _ ev
  obtain ⟨_, _, _, _, edit⟩ := operand p hp
  have law := run_lawful d
  have prim : d.R.tc.primitive d.R.tc.word = true := law.2.2.2.2.2.2.1
  have word : GoodHeld d.R.tc H d.R.tc.word h := primitive_good prim (law.2.2.2.2.2.1 _ prim).1
  by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
  · obtain ⟨i, last⟩ := last
    rw [RowShape.measure_ty last ty]
    exact word
  · rcases RowShape.edit_placed edit (fun i h => last ⟨i, h⟩) ty with addr | ⟨eq, _⟩
    · obtain ⟨T, root, walk⟩ := address_walk addr (RowShape.advance_exists x.advance)
      exact (sound _ T (known_after typed types sound root)).read walk get
    · rw [eq]
      exact word

/-- A put of nothing, or of a value that holds only handles of the list at the
type of its place, or that holds none, leaves a sound store. -/
theorem sound_put (typed : Typed d.R H d.m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t') {W : Place}
    {u u' : Store} {w : Option Held} (sound : Sound d H u) (put : u.put W w = some u')
    (nc : ∀ c, W.root ≠ .constant c) (there : u.placeExists W = true)
    (new : ∀ h, w = some h →
      (∃ t, RowEdit.addressTy d.R.tc u (d.R.rootTy d.st.frames d.m.store) W = some t ∧ GoodHeld d.R.tc H t h) ∨
      (∃ y, W = Place.binding d.f.act y ∧ ∀ T, Named d.R d.fn y T → GoodHeld d.R.tc H T h) ∨
      ∀ v, h = .owned v → Bare v) : Sound d H u' := by
  intro r T known
  by_cases same : r = W.root
  · subst same
    refine (sound _ T known).put put fun h eq => ?_
    rcases new h eq with ⟨t, addr, good⟩ | ⟨y, rfl, good⟩ | bare
    · obtain ⟨T', root, walk⟩ := address_walk addr there
      obtain rfl := known_same typed once root known nc
      exact .inl ⟨t, walk, good⟩
    · refine .inl ⟨T, ?_, good T (known_bind known)⟩
      show RowKept.walk d.R.tc u ⟨.binding d.f.act y, []⟩ T [] = some T
      simp [RowKept.walk]
    · exact .inr bare
  · exact (sound r T known).apart put same

/-- A write leaves a value at its place. -/
theorem advance_leaves {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (adv : RowAdvance r row s a added next t) (wr : a.kind = .write) : ∃ h, t.get? a.place = some h := by
  cases adv with
  | read ha _ _ => rw [ha] at wr; cases wr
  | consume ha _ _ _ => rw [ha] at wr; cases wr
  | write _ _ hp => exact ⟨_, StateProof.get?_put_self hp⟩
  | @claim _ _ _ _ _ _ value _ _ _ hg _ hp =>
    cases value with
    | none =>
      simp only [Option.some.injEq] at hp
      subst hp
      exact ⟨_, hg⟩
    | some _ => exact ⟨_, StateProof.get?_put_self hp⟩

theorem write_sound (typed : Typed d.R H d.m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t')
    (x : RowAccess d) (sound : Sound d H x.before) (wr : x.access.kind = .write) {h : Held}
    (left : x.after.get? x.access.place = some h)
    (new : (∃ t, RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames d.m.store) x.access.place = some t ∧
        GoodHeld d.R.tc H t h) ∨
      (∃ y, x.access.place = Place.binding d.f.act y ∧ ∀ T, Named d.R d.fn y T → GoodHeld d.R.tc H T h) ∨
      ∀ v, h = .owned v → Bare v) : Sound d H x.after := by
  rcases RowShape.advance_write x.advance wr left with put | same
  · rcases RowKept.edit_of_advance x.advance with eq | ⟨_, _, nc⟩
    · rw [← eq]
      exact sound
    · refine sound_put typed once sound put nc (RowShape.advance_exists x.advance) fun h' eq => ?_
      obtain rfl := Option.some.inj eq
      exact new
  · rw [same]
    exact sound

/-! ## The accesses of an event -/

theorem event_access {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post)
    {left right : List (SAccess Ty)} {sa : SAccess Ty}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ sa :: right) :
    ∃ x : RowAccess d, (RowEvent.accesses x.prior).length = (d.captures pre).accesses + left.length ∧
      x.atEvent pre e sa := by
  have at_ := RowShares.static_at split inside
  obtain ⟨x, count⟩ := d.access_at ((d.captures pre).accesses + left.length)
    (by rw [d.access_count]; exact (List.getElem?_eq_some_iff.mp at_).1)
  exact ⟨x, count, post, left, right, split, inside, count⟩

theorem before_at {x : RowAccess d} {n : Nat} {u : Store} (count : (RowEvent.accesses x.prior).length = n)
    (at_ : d.snapshot n = some u) : x.before = u := by
  have h : d.snapshot (RowEvent.accesses x.prior).length = some x.before := x.path.storeBefore
  rw [count, at_] at h
  exact (Option.some.inj h).symm

theorem kind_at {x : RowAccess d} {pre : List (Ev Ty)} {e : Ev Ty} {sa : SAccess Ty} (ev : x.atEvent pre e sa) :
    x.access.kind = sa.kind :=
  (matched_kind (x.positions.2 _ _ _ ev).2.1).1

/-- What the accesses `rs` of the event after `pre`, made after its accesses
`left`, find at the written places of a type is of the list. -/
def Founds (d : RowRun C P Ty) (H : List (ObjId × ObjKind × Ty)) (pre : List (Ev Ty)) (left rs : List (SAccess Ty)) : Prop :=
  ∀ (i : Nat) sa, rs[i]? = some sa → ∀ p t h, sa.place = some p → d.b.placeTy d.R.tc p = some t →
    foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + left.length + i) = some h →
      GoodHeld d.R.tc H t h

/-- Accesses that do not write find only handles of the list, and leave a sound
store, where a consumption keeps the types of the stack's roots. -/
theorem reads_sound (typed : Typed d.R H d.m) (once : ∀ o t t', (o, t) ∈ H → (o, t') ∈ H → t = t')
    (keeps : ∀ x : RowAccess d, x.access.kind = .consume →
      d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before)
    {pre post : List (Ev Ty)} {e : Ev Ty} (split : d.node.evs = pre ++ e :: post) :
    ∀ (rs left right : List (SAccess Ty)) {u : Store}, RowOwners.NoWrites rs →
      evAccesses d.widths d.context (d.captures pre).input pre.length e = left ++ (rs ++ right) →
      d.snapshot ((d.captures pre).accesses + left.length) = some u → Sound d H u →
      d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames d.m.store →
      ∃ u', d.snapshot ((d.captures pre).accesses + (left ++ rs).length) = some u' ∧ Sound d H u' ∧
        Founds d H pre left rs
  | [], left, right, u, _, _, at_, sound, _ => ⟨u, by simpa using at_, sound, fun i sa h => by simp at h⟩
  | sa :: rs, left, right, u, quiet, inside, at_, sound, types => by
    obtain ⟨x, count, ev⟩ := event_access split (left := left) (right := rs ++ right) (sa := sa) (by simpa using inside)
    have bef := before_at count at_
    have kind := kind_at ev
    have next := x.snapshot_after
    rw [count] at next
    subst bef
    have after : Sound d H x.after ∧ d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before := by
      cases hk : x.access.kind with
      | read =>
        rw [RowShape.advance_read x.advance hk]
        exact ⟨sound, rfl⟩
      | write => exact absurd (kind.symm.trans hk) (quiet sa (List.mem_cons_self ..))
      | consume =>
        obtain ⟨put, nc⟩ := RowShape.advance_consume x.advance hk
        exact ⟨sound_put typed once sound put nc (RowShape.advance_exists x.advance) (fun _ eq => nomatch eq),
          keeps x hk⟩
    obtain ⟨u', at', sound', founds⟩ := reads_sound typed once keeps split rs (left ++ [sa]) right
      (fun z hz => quiet z (List.mem_cons_of_mem _ hz)) (by simpa using inside) (by simpa [Nat.add_assoc] using next)
      after.1 (after.2.trans types)
    refine ⟨u', by simpa using at', sound', fun i sa' hi p t h hp ty found => ?_⟩
    cases i with
    | zero =>
      obtain rfl : sa = sa' := by simpa using hi
      have here := x.found
      rw [count] at here
      rw [Nat.add_zero, here] at found
      exact found_good typed x ev types sound hp ty found
    | succ i =>
      refine founds i sa' (by simpa using hi) p t h hp ty ?_
      rw [← found, List.length_append, List.length_singleton]
      congr 1
      omega

/-- What the event's accesses find is of the list where they are accesses that
do not write and then writes. -/
theorem founds_all {pre : List (Ev Ty)} {e : Ev Ty} {L W : List (SAccess Ty)}
    (inside : evAccesses d.widths d.context (d.captures pre).input pre.length e = L ++ W)
    (loud : ∀ sa ∈ W, sa.kind = .write) (founds : Founds d H pre [] L) :
    ∀ p ∈ handlesFound d.widths d.context (d.captures pre).input d.snapshot (RowEvent.accesses d.events)
      pre.length (d.captures pre).accesses e, p ∈ H := by
  rintro ⟨o, u⟩ mem
  unfold handlesFound at mem
  obtain ⟨⟨sa, i⟩, at_, mem⟩ := List.mem_flatMap.mp mem
  have at_ := List.mem_zipIdx_iff_getElem?.mp at_
  rw [inside] at at_
  have at_ : (L ++ W)[i]? = some sa := at_
  dsimp only at mem
  obtain ⟨t, h, quiet, place, found, mem⟩ : ∃ t h, sa.kind ≠ .write ∧
      sa.place.bind (d.context.body.placeTy d.context.tc) = some t ∧
      foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + i) = some h ∧
      (o, u) ∈ h.typedHandles d.context.tc t := by
    cases hk : sa.kind <;> cases hp : sa.place.bind (d.context.body.placeTy d.context.tc) <;>
      cases hf : foundAt d.snapshot (RowEvent.accesses d.events) ((d.captures pre).accesses + i) <;>
      rw [hk, hp, hf] at mem <;>
      first
        | exact (List.not_mem_nil mem).elim
        | exact ⟨_, _, by decide, rfl, rfl, mem⟩
  obtain ⟨p, hp, ty⟩ := Option.bind_eq_some_iff.mp place
  by_cases less : i < L.length
  · rw [List.getElem?_append_left less] at at_
    exact founds i sa at_ p t h hp ty (by rw [List.length_nil, Nat.add_zero]; exact found) o u mem
  · rw [List.getElem?_append_right (Nat.le_of_not_lt less)] at at_
    exact (quiet (loud sa (List.mem_of_getElem? at_))).elim

end HandleTypes
end Kernel
