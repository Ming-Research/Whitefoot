import Whitefoot.OwnProofs.StackWrites
import Whitefoot.OwnProofs.UpdateTarget

/-!
# The write of a returned result (#1674, #1797)

The callee's activation ends and its result is written to the place the
caller's call or update saved. Before the write every frame of the caller's
stack agrees but at that place (`ReturnStep.popped`). `StackWrites` gives each
frame's agreement after the write from the facts of the place a frame asks for (`Site`). The caller has them from
its own row (`Source`) and each frame below from the condition it waits under,
passed down the stack (`WaitingWrites.Apart`); that the place covers no key set
in use holds of every frame (`SavedKeys.callers_clear`).

The callers declare the types of the roots they name as the whole stack did
before the pop: a state's type comes from the binding of an open statement,
and the running frame holds none for a state they name (`callers_type`).
-/

namespace Kernel
namespace UpdateReturn

open StoreEdits RowKept WaitingWrites WaitingKept

/-! ## The frames of the caller's stack -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat} {b : Body Ty} {a : AState Ty}
  {y m' : Machine P} {q p : Place} {ty : Ty} {v : Owned} {L : List Place}

/-- Each frame below the returning one waits, shares its targets and agrees
when the row starts. -/
theorem callers_here (stack : d.st.frames = d.f :: callers)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (suffix : (above :: g :: rest) <:+ d.st.frames) :
    ∃ fn r b a, Here d callers above g rest fn r b a ∧
      (∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a = true) ∧
      ∃ L, frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext) b g.act L [] a = true :=
  let ⟨fn, r, b, a, here, share, agree⟩ :=
    Suspended.here_at d stack callers [] d.f (by rw [stack]; exact List.suffix_refl _)
      (fun _ entry => .inl (entry_writes (view := id) entry))
      (fun _ entry => .inl (entry_writes (view := parts d.R) entry)) (entry_not_constant d stack before)
      before (by rw [← stack]; exact suffix)
  ⟨fn, r, b, a, here, share.imp fun _ held => held.1, agree⟩

/-- A place under one the frame `above` may write through the entries `view`
keeps, or in no root the frames below it name, is so of every frame below. -/
theorem apart_below {view : Body Ty → Body Ty} (stack : d.st.frames = d.f :: callers)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers)
    (cover : ∀ {above g : Frame P} {fn r : Nat} {b : Body Ty} {a : AState Ty}, Waits d.R d.m g above fn r b a →
      ∀ w, Writes d.R d.m view above w →
        coverHeld g.act (b.openBinder r).isSome (writeEntryPlaces d.m.store (view b) g.act) w = true) :
    ∀ (rest : List (Frame P)) (above : Frame P), (above :: rest) <:+ d.st.frames →
      WaitingWrites.Apart d.R d.m view above rest q → ∀ {above' g : Frame P} {rest' : List (Frame P)},
        (above' :: g :: rest') <:+ (above :: rest) → WaitingWrites.Apart d.R d.m view above' (g :: rest') q
  | [], _, _, _, _, _, _, suf => by
    have len := suf.length_le
    simp at len
  | x :: rest, above, suffix, place, _, _, _, suf => by
    rcases List.suffix_cons_iff.mp suf with eq | suf
    · obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      exact place
    · obtain ⟨_, _, _, _, h, _⟩ := callers_here stack before suffix
      exact apart_below stack before cover rest x ((List.suffix_cons above _).trans suffix)
        (place.down h.waits (cover h.waits) h.order) suf

/-! ### The declared types of the callers -/

/-- The callers' activations are older than the returning one. -/
theorem callers_lower (stack : d.st.frames = d.f :: callers) : ∀ x ∈ callers, x.act.2 < d.f.act.2 := by
  have order := (order_of d.reached d.running.2.1 d.running.2.2.1).acts
  rw [stack] at order
  exact fun x hx => ((List.pairwise_cons.mp order).1 x hx).2

/-- The row keeps the types its callers declare. -/
theorem row_types (stack : d.st.frames = d.f :: callers) {gs : List (Frame P)} (sub : ∀ x ∈ gs, x ∈ callers) :
    d.R.rootTy gs d.store = d.R.rootTy gs d.m.store :=
  types_kept d.reached d.running d.ran d.point d.body d.atNode
    (fun x hx => by rw [stack]; exact List.mem_cons_of_mem _ (sub x hx))
    (fun x hx act => by
      have lt := callers_lower stack x (sub x hx)
      rw [act] at lt
      exact (Nat.lt_irrefl _ lt).elim)

/-- So does the end of its activation. -/
theorem drop_types (stack : d.st.frames = d.f :: callers) {gs : List (Frame P)} (sub : ∀ x ∈ gs, x ∈ callers) :
    d.R.rootTy gs (d.store.dropActivation d.f.act) = d.R.rootTy gs d.store :=
  funext fun r => (BelowView.drop d.store d.f.act).rootTy_eq (R := d.R)
    (fun x hx => callers_lower stack x (sub x hx)) r

/-- A root that is none of the running frame's has the type in the callers'
stack that it has with the running frame above: a state has another only
through the binding of a statement that frame has open. -/
theorem callers_type (stack : d.st.frames = d.f :: callers) {x : Root} (out : RowEdits.Outside d x) :
    d.R.rootTy callers d.m.store x = startTy d.toRowContext x := by
  change _ = d.R.rootTy d.st.frames d.m.store x
  rw [stack]
  cases x with
  | binding a n =>
    have ne : (d.f.act == a) = false := beq_false_of_ne fun eq => out.own n (by rw [eq])
    simp only [Realized.rootTy, stackRootTy, List.find?_cons, ne]
  | state o =>
    have no : (d.b.atomicBinders.find? fun y =>
        d.m.store.root? (.binding d.f.act y) == some (.ref ⟨.state o, []⟩)) = none :=
      List.find?_eq_none.mpr fun y hy is => out.statement y hy o [] (beq_iff_eq.mp is) rfl
    simp only [Realized.rootTy, stackRootTy, List.findSome?_cons, d.point, Option.bind_some, d.body, no,
      Option.bind_none]
  | _ => rfl

/-- Once the activation has ended the callers declare the types of their roots
as the whole stack did when the row started. -/
theorem ended_types (stack : d.st.frames = d.f :: callers) (store : y.store = d.store.dropActivation d.f.act)
    {x : Root} (out : RowEdits.Outside d x) : d.R.rootTy callers y.store x = startTy d.toRowContext x := by
  rw [store, drop_types stack fun _ hx => hx, row_types stack fun _ hx => hx]
  exact callers_type stack out

/-- A place the frame `above` saves for its return is apart from one it may
write below the frame that waits for it, or both are one whole binding of a
primitive type. -/
theorem saved_apart (h : Here d callers above g rest fn r b a)
    (place : WaitingWrites.Apart d.R d.m id above (g :: rest) q) (hp : p ∈ above.dests) (nf : p.root.isFrozen = false) {u s : Store} {t : Ty}
    (typed : typedAt d.R.tc u (d.R.rootTy (g :: rest) u) t p = true)
    (typedQ : Foot d.R (g :: rest) q.root → typedAt d.R.tc s (startTy d.toRowContext) ty q = true) :
    q.overlaps p = false ∨ ∃ x u', p = Place.binding g.act x ∧ q = Place.binding g.act x ∧
      b.decl? x = some (u', .own) ∧ d.R.tc.primitive u' = true := by
  have foot := dest_foot d.reached d.running h.suffix hp nf typed
  by_cases prot : p ∈ protectedDest d.R.tc b g.act above.dests
  · left
    rcases place with ⟨w, hw, cover⟩ | off
    · have no := List.all_eq_true.mp (h.waits.allows w hw).2.2 p prot
      have no := ov_apart_of_covers (by simpa using no) (ov_covers_refl p) cover
      unfold Place.overlaps at no ⊢
      rw [Bool.or_comm]
      exact no
    · exact ov_overlaps_of_root fun same => off (by rw [same]; exact foot)
  obtain ⟨x, u', rfl, decl, prim⟩ := unprotected hp prot
  cases over : q.overlaps (Place.binding g.act x) with
  | false => exact .inl rfl
  | true =>
    have root : q.root = .binding g.act x := by
      by_cases same : q.root = (Place.binding g.act x).root
      · exact same
      · rw [ov_overlaps_of_root same] at over
        cases over
    exact .inr ⟨x, u', rfl, h.primitive_whole decl prim root (placeTyped_of_typed (typedQ (by rw [root]; exact Foot.own x))),
      decl, prim⟩

/-- The same, with the type written in place of the binding's. -/
theorem saved_aside (h : Here d callers above g rest fn r b a)
    (place : WaitingWrites.Apart d.R d.m id above (g :: rest) q) (hp : p ∈ above.dests) {u s : Store} {t : Ty}
    (typed : typedAt d.R.tc u (d.R.rootTy (g :: rest) u) t p = true) (fixed : ∀ c, q.root ≠ .constant c)
    (typedQ : Foot d.R (g :: rest) q.root → typedAt d.R.tc s (startTy d.toRowContext) ty q = true) :
    Aside d.R.tc ty q p := by
  rcases saved_apart h place hp typed typedQ with off | ⟨x, u', rfl, whole, decl, prim⟩
  · exact .inl off
  have address := CallFill.address_of_typed fixed (typedQ (by rw [whole]; exact Foot.own x))
  rw [whole] at address
  have same : u' = ty := by
    simpa [RowEdit.addressTy, Place.binding, h.own_type decl, RowEdit.route] using address
  exact .inr ⟨whole.symm, same ▸ prim⟩

/-! ### The write in the callers' stack -/

/-- The machine `y` after the callee's activation has ended, and `m'` with the
result `v` written to `q`. -/
structure After (d : RowDone C P Ty) (callers : List (Frame P)) (y m' : Machine P) (q : Place) (ty : Ty)
    (v : Owned) : Prop where
  stack : d.st.frames = d.f :: callers
  before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers
  store : y.store = d.store.dropActivation d.f.act
  nd : (y.store.roots.map (·.1)).Nodup
  keys : ∀ g ∈ callers, ∀ fn r b a, d.R.nodeOf g.point = some (fn, r) → d.R.prog[fn]? = some b →
    d.R.stateAt fn r = some a → ∀ z ∈ a.holders, z.invalid = none →
      ∀ w, y.store.root? (.binding g.act z.name) = some w → ∀ o ∈ w.selectors, q.covers o = false
  write : Write d.R.tc (d.R.rootTy callers y.store) y.store m'.store y.trace m'.trace q ty v

/-- What `Here` says of a frame is of the node the frame is at. -/
theorem same_node (h : Here d callers above g rest fn r b a) {fn' r' : Nat} {b' : Body Ty} {a' : AState Ty}
    (point : d.R.nodeOf g.point = some (fn', r')) (body : d.R.prog[fn']? = some b')
    (state : d.R.stateAt fn' r' = some a') : fn' = fn ∧ r' = r ∧ b' = b ∧ a' = a := by
  rw [h.waits.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  rw [h.waits.body] at body
  rw [h.waits.state] at state
  exact ⟨rfl, rfl, (Option.some.inj body).symm, (Option.some.inj state).symm⟩

namespace After
variable (k : After d callers y m' q ty v)
include k

theorem root {x : Root} (out : ∀ n, x ≠ .binding d.f.act n) : y.store.root? x = d.store.root? x := by
  rw [k.store]
  exact RootKept.dropActivation_same d.store d.f.act out

/-- The callers declare the types of their roots as the whole stack did when
the row started. -/
theorem types {x : Root} (out : RowEdits.Outside d x) : d.R.rootTy callers y.store x = startTy d.toRowContext x :=
  ended_types k.stack k.store out

/-- And so any of them alone. -/
theorem low_types {gs : List (Frame P)} (sub : ∀ x ∈ gs, x ∈ callers) :
    d.R.rootTy gs y.store = d.R.rootTy gs d.m.store := by
  rw [k.store, drop_types k.stack sub, row_types k.stack sub]

/-- The write keeps the types the callers declare: an owned value goes to no
binding of a statement. -/
theorem wrote_types {gs : List (Frame P)} (sub : ∀ x ∈ gs, x ∈ callers) :
    d.R.rootTy gs m'.store = d.R.rootTy gs y.store := by
  refine RowShares.stackRootTy_put k.write.put ?_
  intro _ h hh c hc n hn same
  obtain ⟨D, declared, _⟩ := typed_walk k.write.typed k.write.fixed k.write.top
  rw [same] at declared
  obtain ⟨⟨i, j⟩, point, body⟩ := Option.bind_eq_some_iff.mp hc
  have body : d.R.prog[i]? = some c := body
  have order := (order_of d.reached d.running.2.1 d.running.2.2.1).acts
  rw [k.stack] at order
  have own := StackOrder.own_declared ((List.pairwise_cons.mp order).2.imp fun h => h.2) (sub h hh) declared
    point body
  obtain ⟨t, ref⟩ := Guards.binder_ref d.reached.1.2.2.2.1 body hn
  rw [own] at ref
  cases ref

/-- The callers declare no binding of the activation that ended. -/
theorem untyped (n : String) (s : Store) : d.R.rootTy callers s (.binding d.f.act n) = none := by
  have order := (order_of d.reached d.running.2.1 d.running.2.2.1).acts
  rw [k.stack] at order
  simp only [Realized.rootTy, stackRootTy]
  cases found : callers.find? (·.act == d.f.act) with
  | none => rfl
  | some g =>
    have act : g.act = d.f.act := by simpa using List.find?_some found
    have lt := ((List.pairwise_cons.mp order).1 g (List.mem_of_find?_eq_some found)).2
    rw [act] at lt
    exact (Nat.lt_irrefl _ lt).elim

variable (h : Here d callers above g rest fn r b a)
include h

theorem binding (x : String) : y.store.root? (.binding g.act x) = d.store.root? (.binding g.act x) :=
  k.root (h.outside (Foot.own x)).own

theorem machine : SameMachine d.m.store y.store g.act := fun n special => (k.binding h n).trans (h.machine n special)

theorem known (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a = true)
    {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) : ∃ w : RowSelection Ty,
      w.Known d.R.tc (d.R.val d.m g) g.act y.store (d.R.rootTy callers y.store) b z := by
  obtain ⟨w, before, after⟩ := h.known_after share mem valid
  have foot : ∀ x, ExitHistory.Selects w.targets w.held.base x → Foot d.R (g :: rest) x := fun x sel =>
    holder_foot d.reached d.running h.suf h.waits.point h.waits.body h.waits.state mem valid before.1 before.2.1
      (.inl sel)
  refine ⟨w, RowShares.known_moved after (RowEdit.known_outside after fun _ => rfl) (fun bad => h.resolved z mem w.loc after.2.2.1 _ bad rfl)
    (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2 ?_ ?_ (k.binding h)⟩
  · intro x hx
    refine k.types (h.outside (foot x.root ?_))
    rcases hx with target | base
    · exact .inl ⟨x, target, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp base
      exact .inr ⟨b, hb, rfl⟩
  · intro x typed
    refine k.root fun n eq => ?_
    rw [eq, k.untyped n] at typed
    cases typed

theorem named (x : String) (p : Place) (ks : List Place)
    (held : y.store.root? (.binding g.act x) = some (.ref p ks)) :
    ReferenceNames.MayHoldRef b x := by
  rw [k.binding h] at held
  rcases CallScope.row_reference d.reached d.running d.ran held rfl with prior | ⟨⟨n, eq⟩, _⟩
  · exact reference_name d.reached d.running h.suf h.waits.point h.waits.body (ts := [p]) prior rfl
  · exact ((h.outside (Foot.own x)).own n eq).elim

/-- What the frame's agreement rests on once the callee's activation has ended. -/
theorem facts (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a = true) :
    Facts d.R.tc (d.R.val d.m g) y.store (d.R.rootTy callers y.store) b g.act a where
  unprepared := unprepared_same (k.machine h) k.nd h.waits.unprepared
  own _ live := h.live_own live
  machine _ special := h.machine_dead special
  declared x _ decl := (k.types (h.outside (Foot.own x))).trans (h.own_type decl)
  resolved := h.resolved
  named := k.named h
  known _ mem valid := k.known h share mem valid

/-- The frame bears the write, where the place written is in none of its
bindings that is not live and no proper ancestor of an entry target it
reaches. -/
theorem site (dead : ∀ x, x ∉ a.live → q.root ≠ .binding g.act x)
    (entries : ∀ x, b.inRow x = true → ∀ w, d.m.store.root? (.binding g.act (entryName x)) = some w →
      ∀ z ∈ w.targets.getD [], Protected q z)
    (clear : ∀ z ∈ a.holders, z.invalid = none → ∀ w, y.store.root? (.binding g.act z.name) = some w →
      w.selectsInside q = false) : Site y.store b g.act a q where
  dead := dead
  entries x row w root z hz := entries x row w ((k.machine h _ (Creation.entry_machine x)).symm.trans root) z hz
  clear := clear
  keys z mem valid w root := k.keys g (h.low g List.mem_cons_self) fn r b a h.waits.point h.waits.body
    h.waits.state z mem valid w root

/-- A place the frame above saves for its return is settled. -/
theorem saved (place : WaitingWrites.Apart d.R d.m id above (g :: rest) q) (hp : p ∈ above.dests) (nf : p.root.isFrozen = false) {u : Store} {t : Ty}
    (typed : typedAt d.R.tc u (d.R.rootTy (g :: rest) u) t p = true) : Settled q m'.store p :=
  k.write.settled (saved_aside h place hp nf typed k.write.fixed fun foot =>
    (EntriesTyped.typedAt_root (k.types (h.outside foot)).symm).trans k.write.typed)

omit h in
/-- The frames below `above` agree after the write, where the place written is
under one `above` may write or in no root they name. -/
theorem below (rest : List (Frame P)) (holes : List Place) (above : Frame P) (suffix : (above :: rest) <:+ d.st.frames)
    (place : WaitingWrites.Apart d.R d.m id above rest q) (same : SameMachine y.store m'.store above.act)
    (settled : ∀ p ∈ holes, Settled q m'.store p)
    (old : (d.R.valuedAt d.m).SuspendedAgree y callers (q :: holes) above rest) :
    (d.R.valuedAt d.m).SuspendedAgree m' callers holes above rest := by
  refine below_write (R := d.R.valuedAt d.m) (full := above :: rest) k.write rfl (k.wrote_types fun _ hx => hx)
    (fun above' g rest' suf => ?_) (fun above' g rest' suf => ?_) rest (q :: holes) holes above (List.suffix_refl _)
    (fun _ hp => hp) (fun _ hp => List.mem_cons_of_mem _ hp) same settled old
  · obtain ⟨_, _, _, _, h, _⟩ := callers_here k.stack k.before (suf.trans suffix)
    exact k.wrote_types h.low
  · obtain ⟨fn, r, b, a, h, share, _, agree⟩ := callers_here k.stack k.before (suf.trans suffix)
    have place' := apart_below k.stack k.before (fun waits w hw => (waits.allows w hw).1) rest above suffix place suf
    have parts : rowsApartHeld d.m.store b g.act = true ∧ heldWellFormed d.m.store g.act = true := by
      unfold frameAgrees at agree
      simp only [Bool.and_eq_true] at agree
      exact ⟨agree.1.2.1.1, agree.1.2.2⟩
    obtain ⟨fn₁, r₁, b₁, a₁, point₁, body₁, state₁, clear⟩ :=
      pending_clear (d := q) rest (q :: holes) above (List.mem_cons_self) old g (mem_below suf)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h point₁ body₁ state₁
    refine ⟨fn₁, r₁, b₁, a₁, h.waits.point, h.waits.body, h.waits.state, k.facts h share,
      k.site h (fun x out => dead_apart h.waits place' out)
        (fun x row w root z hz =>
          entry_protects d.reached d.running h.suf h.order h.waits place' parts.1 parts.2 row root hz) clear,
      fun p hp u typed => ⟨k.saved h place' hp typed, ?_⟩⟩
    have typed : typedAt d.R.tc y.store (d.R.rootTy (g :: rest') y.store) u p = true := typed
    change d.R.rootTy callers y.store p.root = d.R.rootTy (g :: rest') y.store p.root
    have out := h.outside (dest_foot d.reached d.running h.suffix hp typed)
    rw [k.low_types h.low] at typed ⊢
    rw [k.types out]
    exact suffix_root d.reached (Here.strand (d := d)) h.suf typed

end After

/-! ## The caller -/

/-- A binding of the caller that holds the place its result goes to is live. -/
theorem source_live (h : Here d callers above g rest fn r b a)
    (src : Source b g.act a.live (StateHeld.Opened d.R g) d.m.store q) {s : Store}
    (typed : typedAt d.R.tc s (d.R.rootTy (g :: rest) s) ty q = true)
    (wf : heldWellFormed d.m.store g.act = true) {x : String} (out : x ∉ a.live) :
    q.root ≠ .binding g.act x := by
  intro root
  rcases src with ⟨e, _, _, z, hz, cover⟩ | ⟨x', root', live⟩ | ⟨o, root', _⟩
  · cases held : d.m.store.root? (.binding g.act (entryName e.path.param)) with
    | none =>
      rw [held, heldRowPlaces_none] at hz
      cases hz
    | some w =>
      rw [held] at hz
      obtain ⟨t, ht, rfl⟩ := heldRowPlaces_target hz
      exact ov_entry_outside (Bool.and_eq_true_iff.mp wf).1 _ held t ht x
        ((ov_covers_iff.mp cover).1.symm.trans root)
  · obtain ⟨_, rfl⟩ := Root.binding.inj (root.symm.trans root')
    refine out (live ?_)
    obtain ⟨u, typed, _⟩ := typed_binding root typed
    rw [root] at typed
    cases decl : b.decl? x with
    | none => simp [Realized.rootTy, stackRootTy, h.waits.point, h.waits.body, decl] at typed
    | some w =>
      obtain ⟨t, mode⟩ := w
      cases mode <;> simp [Realized.rootTy, stackRootTy, h.waits.point, h.waits.body, decl] at typed
      simp [Body.isOwn, decl]
  · rw [root] at root'
    cases root'

namespace After
variable (k : After d (g :: rest) y m' q ty v) (h : Here d (g :: rest) above g rest fn r b a)
  (src : Source b g.act a.live (StateHeld.Opened d.R g) d.m.store q)
include k h src

/-- A binding of the caller that holds the place written is live. -/
theorem source_dead (wf : heldWellFormed d.m.store g.act = true) {x : String} (out : x ∉ a.live) :
    q.root ≠ .binding g.act x :=
  source_live h src k.write.typed wf out

omit k in
/-- No entry target the caller's row reaches lies strictly inside the place
written. -/
theorem source_entries (apart : rowsApartHeld d.m.store b g.act = true)
    (wf : heldWellFormed d.m.store g.act = true) {x : String} (row : b.inRow x = true) {w : Held}
    (root : d.m.store.root? (.binding g.act (entryName x)) = some w) {z : Place} (hz : z ∈ w.targets.getD [])
    (nf : q.root.isFrozen = false) : Protected q z := by
  rcases src with ⟨e, he, writes, t, ht, cover⟩ | ⟨x', root', _⟩ | ⟨o, root', opened⟩
  · by_cases same : q.root = z.root
    · exact EntriesTyped.entry_protected apart wf row root hz he writes ht cover nf
    · exact EntriesTyped.protect_apart same
  · exact EntriesTyped.protect_apart fun same =>
      ov_entry_outside (Bool.and_eq_true_iff.mp wf).1 x root z hz x' (same.symm.trans root')
  · by_cases same : q.root = z.root
    · obtain ⟨ts, ht, mem⟩ := targets_mem hz
      obtain ⟨j, _, last, _⟩ := ExitHistory.recordedAt d.reached _ w ts root ht
      obtain ⟨u, hu, below⟩ := named_open d.reached d.running h.suf (o := o)
        (.inl ⟨x, j, ts, w.support, last, .inl (.inl ⟨z, mem, same.symm.trans root'⟩)⟩)
      exact ((List.pairwise_cons.mp h.order.opened).1 u hu opened below).elim
    · exact EntriesTyped.protect_apart same

omit k in
/-- The place written is under one the caller may write, or in no root the
frames below it name. -/
theorem source_apart : WaitingWrites.Apart d.R d.m id g rest q := by
  rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, root, _⟩ | ⟨o, root, opened⟩
  · exact .inl ⟨z, ⟨fn, r, b, h.waits.point, h.waits.body, WriteSource.entry_place he writes hz⟩, cover⟩
  · refine .inr fun foot => ?_
    rw [root] at foot
    obtain ⟨z, hz, _, le⟩ := foot
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le ((List.pairwise_cons.mp h.order.acts).1 z hz).2)
  · refine .inr fun foot => ?_
    rw [root] at foot
    obtain ⟨z, hz, below⟩ := foot
    exact (List.pairwise_cons.mp h.order.opened).1 z hz opened below

end After

end UpdateReturn
end Kernel
