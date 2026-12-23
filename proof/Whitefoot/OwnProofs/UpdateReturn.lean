import Whitefoot.OwnProofs.CallReturn
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.UpdateTarget

/-!
# A return to an update (#1674)

The callee's activation ends and its result is written to the place the
update saved. Before the write every frame of the caller's stack agrees but at
that place (`Realized.StepFrom.afterDrop`). The write is one edit, a chain of
length one (`StoreEdits.Chain`), so `WaitingKept.Carries` gives each frame's
agreement after it, and `CallFill.fill` closes the hole.

A frame asks three facts of the place: it is in no binding of the frame that is
not live, it is no proper ancestor of an entry target the frame's row
reaches, and it covers no key set a valid reference of the frame depends on.
The caller has the first two from its own row (`Source`), and each
frame below from the condition it waits under, passed down the stack
(`WaitingWrites.Apart`). The third holds of every frame: the place holds no
release work until the write (`hole_quiet`), and a key set that selects is
live and owns its storage (`selector_work`).
-/

namespace Kernel
namespace UpdateReturn

open StoreEdits RowKept WaitingWrites WaitingKept

/-! ## The write -/

section Edit
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {rt : Root → Option Ty} {s t : Store}
  {tr tr' : History} {q z : Place} {ty : Ty} {v : Owned}

/-- An edit at `q` keeps what it is no proper ancestor of. -/
def around (q : Place) : Limits where
  kept := Protected q
  apart z := q.overlaps z = false
  under := [q]

/-- The result `v` of type `ty` is written to the ready place `q`. -/
structure Write (tc : TypeCells Ty) (rt : Root → Option Ty) (s t : Store) (tr tr' : History) (q : Place)
    (ty : Ty) (v : Owned) : Prop where
  law : LawfulCells tc
  put : s.put q (some (.owned v)) = some t
  root : ∃ a n, q.root = .binding a n
  position : pendingPosition tc s rt ty q = true
  fit : fitsTy tc ty v = true
  ranges : rangesWellFormed s = true
  nd : (t.roots.map (·.1)).Nodup
  recorded : ∀ r w ts, s.root? r = some w → w.targets = some ts → ∃ i, lastBind tr r = some (i, ts, w.support)
  trace : ∃ x a, tr' = tr.push ⟨x, Creation.written q, a, false⟩

omit [DecidableEq Ty] in
/-- A place an edit is at or above, and is no proper ancestor of, is the
edited one. -/
theorem same_of_protected (cover : q.covers z = true) (kept : Protected q z) : z = q := by
  obtain ⟨root, pre⟩ := ov_covers_iff.mp cover
  have len : z.path.length ≤ q.path.length :=
    Nat.le_of_not_lt fun lt => kept q cover lt (ov_covers_refl q)
  exact covers_antisymm (ov_covers_iff.mpr ⟨root.symm, by
    rw [pre.eq_of_length (Nat.le_antisymm pre.length_le len)]; exact List.prefix_refl _⟩) cover

omit [DecidableEq Ty] in
theorem still_around {r : Root} (ne : q.root ≠ r) : (around q).still r :=
  .inl (ov_overlaps_of_root ne)

omit [DecidableEq Ty] in
/-- No step of a storage's type ends at its slots component. -/
theorem slots_untyped {o : Place} {T A : Ty} (storage : RowEdit.storageAt tc s rt o = some T)
    (address : RowEdit.addressTy tc s rt (o.below [Layout.slots]) = some A) : False := by
  obtain ⟨at', _, el, elem⟩ := RowEdit.storage_facts storage
  unfold RowEdit.addressTy at at' address
  cases top : rt o.root with
  | none => simp [top] at at'
  | some U =>
    have short : RowEdit.route tc s ⟨o.root, []⟩ U o.path = some T := by simpa [top] using at'
    have long : RowEdit.route tc s ⟨o.root, []⟩ U (o.path ++ [Layout.slots]) = some A := by
      simpa [Place.below, top] using address
    have bad := RowEdit.route_cut short long
    simp [RowEdit.route, elem] at bad

/-- A place that covers a live key set holds release work: the set's own
storage. -/
theorem selector_work {y : Place} (live : selectorBacked (s.get? y) = true) (cover : q.covers y = true) :
    ∃ w, s.get? q = some w ∧ w.releaseWork = true := by
  obtain ⟨ps, get⟩ : ∃ ps, s.get? y = some (.owned (.agg true 0 ps)) := by
    unfold selectorBacked at live
    split at live
    · exact ⟨_, by assumption⟩
    · cases live
  have work : (Owned.agg true 0 ps).releaseWork = true := by
    cases h : (Owned.agg true 0 ps).releaseWork with
    | true => rfl
    | false => cases (RowOwners.empty_agg.mp h).1
  have above : ∀ {u w : Owned} {l : Path}, u.at? l = some w → w.releaseWork = true → u.releaseWork = true := by
    intro u w l part full
    cases h : u.releaseWork with
    | true => rfl
    | false =>
      rw [RowOwners.empty_at h part] at full
      cases full
  obtain ⟨same, rest, path⟩ := ov_covers_iff.mp cover
  obtain ⟨qr, qp⟩ := q
  obtain ⟨yr, yp⟩ := y
  dsimp only at same path
  subst same
  subst path
  cases rest with
  | nil =>
    rw [List.append_nil] at get
    exact ⟨_, get, work⟩
  | cons i l =>
    cases root : s.root? yr with
    | none => cases qp <;> simp [Store.get?, root] at get
    | some h =>
      cases h with
      | owned v =>
        cases qp with
        | nil =>
          refine ⟨.owned v, root, ?_⟩
          simp only [Store.get?, root, List.nil_append] at get
          obtain ⟨w, part, eq⟩ := Option.map_eq_some_iff.mp get
          cases eq
          exact above part work
        | cons j m =>
          simp only [Store.get?, root, List.cons_append] at get
          obtain ⟨w, part, eq⟩ := Option.map_eq_some_iff.mp get
          cases eq
          rw [← List.cons_append, ov_at?_append] at part
          obtain ⟨u, found, part⟩ := Option.bind_eq_some_iff.mp part
          exact ⟨.owned u, by simp [Store.get?, root, found], above part work⟩
      | _ => cases qp <;> simp [Store.get?, root] at get

/-- A reference that selects nothing strictly inside a typed place selects
places a write there keeps. -/
theorem clear_targets {b : Body Ty} {act : ActId} {val : Valuation} {h : Holder Ty} {w : RowSelection Ty}
    (ranges : rangesWellFormed s = true) (known : w.Known tc val act s rt b h)
    (address : RowEdit.addressTy tc s rt q = some ty) (clear : w.held.selectsInside q = false) :
    (∀ x ∈ w.targets, Protected q x) ∧ (∀ o ∈ w.held.base, Protected q (o.below [Layout.slots])) ∧
      ∀ o ∈ w.held.base, q.covers o = false := by
  obtain ⟨root, targets, _, _, qualified, _⟩ := known
  obtain ⟨_, base⟩ := RowEditAccess.targets_typed targets qualified
  cases held : w.held with
  | owned o => rw [held] at targets; cases targets
  | ref x =>
    rw [held] at targets clear
    refine ⟨fun y hy => ?_, fun o ho => (by cases ho), fun o ho => (by cases ho)⟩
    rw [← Option.some.inj targets] at hy
    obtain rfl := List.mem_singleton.mp hy
    refine protect fun cover => ?_
    simp only [Held.selectsInside, cover, Bool.true_and, bne_eq_false_iff_eq] at clear
    rw [clear]
    exact Nat.le_refl _
  | range o es =>
    rw [held] at targets clear root
    have off : q.covers o = false := clear
    obtain ⟨T, storage⟩ := base o (by rw [held]; rfl)
    refine ⟨fun y hy => ?_, fun o' ho => ?_, fun o' ho => ?_⟩
    · rw [← Option.some.inj targets] at hy
      obtain ⟨k, rfl⟩ := (ov_root_range ranges root).1 y hy
      refine protect fun cover => ?_
      rcases EntryOccupancy.cover_two cover with above | slots | here
      · rw [off] at above; cases above
      · rw [slots] at address
        exact (slots_untyped storage address).elim
      · rw [here]; exact Nat.le_refl _
    · obtain rfl : o = o' := Option.some.inj ho
      refine protect fun cover => ?_
      rcases EntryOccupancy.cover_one cover with above | here
      · rw [off] at above; cases above
      · rw [here]; exact Nat.le_refl _
    · obtain rfl : o = o' := Option.some.inj ho
      exact off

namespace Write
variable (h : Write tc rt s t tr tr' q ty v)
include h

theorem typed : typedAt tc s rt ty q = true := (Bool.and_eq_true_iff.mp h.position).1

theorem fixed (c : String) : q.root ≠ .constant c := by
  obtain ⟨a, n, root⟩ := h.root
  intro eq
  rw [root] at eq
  cases eq

theorem address : RowEdit.addressTy tc s rt q = some ty := CallFill.address_of_typed h.fixed h.typed

theorem value : t.get? q = some (.owned v) := StateProof.get?_put_self h.put

theorem chain : Chain (around q) tc rt s t :=
  .step .refl {
    edit := .inr ⟨_, h.put⟩
    wf := h.ranges
    fixed := h.fixed
    protect := fun _ kept => kept
    clear := fun _ apart => apart
    under := fun _ _ _ => ⟨q, List.mem_singleton_self _, ov_covers_refl q, ty, h.typed⟩
    form := .inr (.inl ⟨ty, h.address⟩) }

theorem root_kept {r : Root} (ne : q.root ≠ r) : t.root? r = s.root? r := h.chain.root (still_around ne)

theorem ranges_kept : rangesWellFormed t = true := by
  obtain ⟨w, rfl⟩ := resultRoot h.put
  apply List.all_eq_true.mpr
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · rfl
  · exact List.all_eq_true.mp h.ranges z (List.mem_filter.mp hz).1

/-- A kept place keeps the shape of its value, and the write closes its hole. -/
theorem fits {u : Ty} {L : List Place} (kept : Protected q z) (typed : typedAt tc s rt u z = true)
    (old : holdsFitExcept tc s u z (q :: L) = true) : holdsFitExcept tc t u z L = true := by
  refine CallFill.fill (.inr ⟨_, h.put⟩) h.fixed h.position h.value h.fit typed (fun cover _ => ?_)
    (fun cover => same_of_protected cover kept) old
  refine CallFill.address_of_typed (fun c eq => h.fixed c ?_) typed
  exact (ov_covers_iff.mp cover).1.trans eq

/-- A reference stays valid where the write is above none of what it selects
and covers no key set it depends on. -/
theorem valid {r : Root} {w : Held} {ts : List Place} (held : s.root? r = some w) (targets : w.targets = some ts)
    (kept : ∀ x ∈ ts, Protected q x) (base : ∀ o ∈ w.base, q.covers o = false)
    (keys : ∀ o ∈ w.selectors, q.covers o = false) (old : refValid tr r = true) :
    refValid tr' r = true := by
  obtain ⟨i, last⟩ := h.recorded r w ts held targets
  obtain ⟨x, a, rfl⟩ := h.trace
  apply Creation.valid_push last old _ (by simp [Creation.last_push, Creation.written])
  intro ev he
  change some (.write q : InvEv Place Root) = some ev at he
  cases he
  refine ⟨List.any_eq_false.mpr fun y hy hit => ?_, ?_, rfl⟩
  · simp only [invalidates, machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.isPrefixOf_iff_prefix] at hit
    exact kept y hy q (ov_covers_iff.mpr ⟨hit.1.1.symm, hit.2⟩) hit.1.2 (ov_covers_refl q)
  · change w.support.places.any (rangePathEnds (.write q)) = false
    refine List.any_eq_false.mpr fun o ho hit => ?_
    have no : q.covers o = false := by
      rcases List.mem_append.mp ho with range | key
      · exact base o (Option.mem_toList.mp range)
      · exact keys o key
    have off : rangePathEnds (.write q : InvEv Place Root) o = false := by
      simpa [rangePathEnds, invalidates, rangePathRel] using no
    rw [off] at hit
    cases hit

/-- What a frame that agrees but at `q` keeps across the write, where `q` is in
none of its bindings that is not live and no proper ancestor of an entry target
it reaches or of what a valid reference of its selects, and covers no key set
such a reference depends on. -/
theorem carries {val : Valuation} {b : Body Ty} {act : ActId} {a : AState Ty} {L : List Place}
    (unprepared : noPreparedRefs s act = true) (own : ∀ x ∈ a.live, ∃ u, b.decl? x = some (u, .own))
    (machine : ∀ x, machineName x = true → x ∉ a.live)
    (declared : ∀ x u, b.decl? x = some (u, .own) → rt (.binding act x) = some u)
    (resolved : ∀ z ∈ a.holders, ∀ l ∈ z.targets, Joins.Resolved l)
    (named : ∀ x p ks, s.root? (.binding act x) = some (.ref p ks) → ReferenceNames.MayHoldRef b x)
    (dead : ∀ x, x ∉ a.live → q.root ≠ .binding act x)
    (entries : ∀ x, b.inRow x = true → ∀ w, s.root? (.binding act (entryName x)) = some w →
      ∀ z ∈ w.targets.getD [], Protected q z)
    (known : ∀ z ∈ a.holders, z.invalid = none → ∃ w : RowSelection Ty, w.Known tc val act s rt b z)
    (clear : ∀ z ∈ a.holders, z.invalid = none → ∀ w, s.root? (.binding act z.name) = some w →
      w.selectsInside q = false)
    (keys : ∀ z ∈ a.holders, z.invalid = none → ∀ w, s.root? (.binding act z.name) = some w →
      ∀ o ∈ w.selectors, q.covers o = false)
    (quiet : ∀ p ∈ L, ∀ x, p.root = .binding act x → ∀ w, t.get? p = some w → w.releaseWork = false) :
    WaitingKept.Carries (around q) tc val rt rt s t tr tr' b act a (q :: L) L where
  law := h.law
  chain := h.chain
  nd := h.nd
  ranges := h.ranges_kept
  unprepared := unprepared
  own := own
  machine := machine
  declared := declared
  still x out := still_around (dead x out)
  live x _ := fun _ _ lt => absurd lt (Nat.not_lt_zero _)
  entries := entries
  entryTypes _ _ _ _ _ _ _ _ := rfl
  resolved := resolved
  named := named
  known z mem valid := by
    obtain ⟨w, known⟩ := known z mem valid
    obtain ⟨kept, base, _⟩ := clear_targets h.ranges known h.address (clear z mem valid _ known.1)
    exact ⟨w, known, fun x hx => ⟨kept x hx, rfl⟩, base⟩
  keys z mem valid w root o ho := protect fun cover => by
    rcases EntryOccupancy.cover_one cover with above | here
    · rw [keys z mem valid w root o ho] at above
      cases above
    · rw [here]
      exact Nat.le_refl _
  valid z mem valid ref := by
    obtain ⟨w, known⟩ := known z mem valid
    obtain ⟨kept, _, base⟩ := clear_targets h.ranges known h.address (clear z mem valid _ known.1)
    exact h.valid known.1 known.2.1 kept base (keys z mem valid _ known.1) ref
  fit _ _ kept typed old := h.fits kept typed old
  temps n u arg old := by
    have ne : q.root ≠ (Place.binding act n).root := dead n (machine n (Creation.arg_reserved arg))
    have above : (Place.binding act n).covers q = false :=
      Bool.eq_false_iff.mpr fun cover => ne (ov_covers_iff.mp cover).1
    have below : q.covers (Place.binding act n) = false :=
      Bool.eq_false_iff.mpr fun cover => ne (ov_covers_iff.mp cover).1.symm
    simpa only [holdsFitExcept, exemptUnder, List.filterMap_cons, above, below, Bool.false_eq_true,
      ↓reduceIte] using old
  quiet := quiet

end Write
end Edit

/-! ## The frames of the caller's stack -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}
  {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat} {b : Body Ty} {a : AState Ty}
  {y m' : Machine P} {q p : Place} {ty : Ty} {v : Owned} {L : List Place}

/-- Each frame below the returning one waits, shares its targets and agrees
when the row starts. -/
theorem callers_here (stack : d.st.frames = d.f :: callers)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (suffix : (above :: g :: rest) <:+ d.st.frames) :
    ∃ fn r b a, Here d callers above g rest fn r b a ∧
      (∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a = true) ∧
      ∃ L, frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d) b g.act L [] a = true :=
  let ⟨fn, r, b, a, here, share, agree⟩ :=
    Suspended.here_at d stack callers [] d.f (by rw [stack]; exact List.suffix_refl _)
      (fun _ entry => .inl (entry_writes (view := id) entry))
      (fun _ entry => .inl (entry_writes (view := parts d.R) entry)) before (by rw [← stack]; exact suffix)
  ⟨fn, r, b, a, here, share.imp fun _ held => held.1, agree⟩

/-! ### The place before the write -/

/-- A place a control writes later, in a binding of a frame that agrees, holds
no release work. -/
theorem hole_owned {tc : TypeCells Ty} {val : Valuation} {s : Store} {tr : History} {rt : Root → Option Ty}
    {act : ActId} {releasing : List Place} {x : String} {w : Held}
    (agree : frameAgrees tc val s tr rt b act L releasing a = true) (hole : q ∈ L) (root : q.root = .binding act x)
    (value : s.get? q = some w) : w.releaseWork = false := by
  unfold frameAgrees at agree
  simp only [Bool.and_eq_true] at agree
  have was := List.all_eq_true.mp (Bool.and_eq_true_iff.mp agree.1.1.2).2 q hole
  simpa [root, value] using was

omit [Code C P] in
/-- And so of each waiting frame, whose agreement leaves out the place. -/
theorem hole_quiet {R : Realized C P Ty} {frames : List (Frame P)} {x : String} {w : Held} :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), q ∈ holes →
      R.SuspendedAgree y frames holes above rest → ∀ k ∈ rest, q.root = .binding k.act x →
      y.store.get? q = some w → w.releaseWork = false
  | [], _, _, _, _, _, mem, _, _ => by cases mem
  | g :: rest, holes, above, hole, old, k, mem, root, value => by
    simp only [Realized.SuspendedAgree] at old
    rcases List.mem_cons.mp mem with eq | mem
    · obtain ⟨_, _, _, _, _, _, _, agree⟩ := old.1
      rw [eq] at root
      exact hole_owned agree (List.mem_append_left _ hole) root value
    · exact hole_quiet rest _ g (List.mem_append_left _ hole) old.2.2.2 k mem root value

omit [Code C P] [DecidableEq Ty] in
/-- A stack gives a binding a type only where one of its frames declares it or
the entry's caller has it. -/
theorem declaring {R : Realized C P Ty} {frames : List (Frame P)} {s : Store} {act : ActId} {x : String} {u : Ty}
    (typed : R.rootTy frames s (.binding act x) = some u) :
    (∃ k ∈ frames, k.act = act) ∨ R.nodeOf.callerTy (.binding act x) = some u := by
  simp only [Realized.rootTy, stackRootTy] at typed
  cases found : frames.find? (·.act == act) with
  | none =>
    simp only [found] at typed
    exact .inr typed
  | some k => exact .inl ⟨k, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

/-- The machine `y` after the callee's activation has ended, and `m'` with the
result `v` written to `q`. -/
structure After (d : RowContext C P Ty) (callers : List (Frame P)) (y m' : Machine P) (q : Place) (ty : Ty)
    (v : Owned) : Prop where
  sequential : d.R.prog.sequential = true
  stack : d.st.frames = d.f :: callers
  before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers
  store : y.store = d.store.dropActivation d.f.act
  nd : (y.store.roots.map (·.1)).Nodup
  empty : ∀ w, y.store.get? q = some w → w.releaseWork = false
  write : Write d.R.tc (d.R.rootTy callers y.store) y.store m'.store y.trace m'.trace q ty v

/-- The place `p` a frame saves for its own return is still ready for it: the
write is no proper ancestor of it, and leaves no release work in it. -/
def Settled (q : Place) (t : Store) (p : Place) : Prop :=
  Protected q p ∧ (q.overlaps p = false ∨ ∀ w, t.get? p = some w → w.releaseWork = false)

theorem protected_apart (away : q.overlaps p = false) : Protected q p := by
  intro r cover _ hit
  unfold Place.overlaps at away
  rw [ov_covers_trans hit cover] at away
  cases away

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

/-- The callers declare the types of their roots as the whole stack did. -/
theorem types {x : Root} (out : ∀ n, x ≠ .binding d.f.act n) (s : Store) :
    d.R.rootTy callers s x = startTy d x := by
  change _ = d.R.rootTy d.st.frames d.m.store x
  rw [Realized.rootTy_store k.sequential callers s d.m.store, k.stack]
  exact (topRootTy (R := d.R) k.sequential d.f callers _ x out).symm

/-- The callers declare no binding of the activation that ended. -/
theorem untyped (n : String) (s : Store) : d.R.rootTy callers s (.binding d.f.act n) = none := by
  have order := (order_of d.reached d.running.2.1 d.running.2.2.1).acts
  rw [k.stack] at order
  simp only [Realized.rootTy, stackRootTy]
  cases found : callers.find? (·.act == d.f.act) with
  | none =>
    exact StackOrder.callerTy_none d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
      (by rw [k.stack]; exact List.mem_cons_self) n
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

theorem known (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a = true)
    {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) : ∃ w : RowSelection Ty,
      w.Known d.R.tc (d.R.val d.m g) g.act y.store (d.R.rootTy callers y.store) b z := by
  obtain ⟨w, before, after⟩ := h.known_after share mem valid
  have foot : ∀ x, ExitHistory.Selects w.targets w.held.base x → Foot d.R (g :: rest) x := fun x sel =>
    holder_foot d.reached d.running h.suf h.waits.point h.waits.body h.waits.state mem valid before.1 before.2.1
      (.inl sel)
  refine ⟨w, RowShares.known_moved after (fun bad => h.resolved z mem w.loc after.2.2.1 _ bad rfl)
    (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2 ?_ ?_ (k.binding h)⟩
  · intro x hx
    refine k.types (h.outside (foot x.root ?_)).own _
    rcases hx with target | base
    · exact .inl ⟨x, target, rfl⟩
    · exact .inr ⟨x, base, rfl⟩
  · intro x typed
    refine k.root fun n eq => ?_
    rw [eq, k.untyped n] at typed
    cases typed

theorem named (x : String) (p : Place) (ks : List Place)
    (held : y.store.root? (.binding g.act x) = some (.ref p ks)) :
    ReferenceNames.MayHoldRef b x := by
  rw [k.binding h] at held
  rcases CallScope.row_reference d.reached d.running d.result held rfl with prior | ⟨⟨n, eq⟩, _⟩
  · exact reference_name d.reached d.running h.suf h.waits.point h.waits.body (ts := [p]) prior rfl
  · exact ((h.outside (Foot.own x)).own n eq).elim

omit h in
/-- The place written covers no key set a valid reference of the frame depends
on: it holds no release work, and a live key set does. -/
theorem keys_apart {holes : List Place}
    (old : frameAgrees d.R.tc (d.R.val d.m g) y.store y.trace (d.R.rootTy callers y.store) b g.act holes [] a = true) :
    ∀ z ∈ a.holders, z.invalid = none → ∀ w, y.store.root? (.binding g.act z.name) = some w →
      ∀ o ∈ w.selectors, q.covers o = false := by
  intro z mem valid w root o ho
  obtain ⟨v, _, root', _, _, _, _, fits⟩ := holder_of_frameAgrees old mem valid
  obtain rfl := Option.some.inj (root.symm.trans root')
  have live : selectorRootsLive y.store w = true := by
    unfold heldFits at fits
    split at fits
    · exact (Bool.and_eq_true_iff.mp fits).2
    · cases fits
  refine Bool.eq_false_iff.mpr fun cover => ?_
  obtain ⟨u, value, work⟩ := selector_work (List.all_eq_true.mp live o ho) cover
  rw [k.empty u value] at work
  cases work

/-- The frame agrees after the write, where the place written is in none of its
bindings that is not live and no proper ancestor of an entry target it
reaches. -/
theorem frame (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a = true)
    (dead : ∀ x, x ∉ a.live → q.root ≠ .binding g.act x)
    (entries : ∀ x, b.inRow x = true → ∀ w, d.m.store.root? (.binding g.act (entryName x)) = some w →
      ∀ z ∈ w.targets.getD [], Protected q z)
    (clear : ∀ z ∈ a.holders, z.invalid = none → ∀ w, y.store.root? (.binding g.act z.name) = some w →
      w.selectsInside q = false)
    (settled : ∀ p ∈ L, Settled q m'.store p)
    (old : frameAgrees d.R.tc (d.R.val d.m g) y.store y.trace (d.R.rootTy callers y.store) b g.act (q :: L) [] a =
      true) :
    frameAgrees d.R.tc (d.R.val d.m g) m'.store m'.trace (d.R.rootTy callers m'.store) b g.act L [] a = true := by
  rw [Realized.rootTy_store k.sequential callers m'.store y.store]
  have owners : ownersLive y.store b g.act (q :: L) [] a = true := by
    unfold frameAgrees at old
    simp only [Bool.and_eq_true] at old
    exact old.1.1.2
  refine (k.write.carries (unprepared_same (k.machine h) k.nd h.waits.unprepared) (fun x live => h.live_own live)
    (fun x special => h.machine_dead special)
    (fun x u decl => (k.types (h.outside (Foot.own x)).own _).trans (h.own_type decl)) h.resolved (k.named h) dead
    (fun x row w root z hz => entries x row w ?_ z hz) (fun z mem valid => k.known h share mem valid) clear
    (k.keys_apart old) ?_).agrees old
  · rw [← root]
    exact (k.machine h _ (Creation.entry_machine x)).symm
  · intro p hp x root w value
    rcases (settled p hp).2 with away | quiet
    · rw [k.write.chain.value away] at value
      have was := List.all_eq_true.mp (Bool.and_eq_true_iff.mp owners).2 p (List.mem_cons_of_mem _ hp)
      simpa [root, value] using was
    · exact quiet w value

/-- A place the frame above saves for its return is settled. -/
theorem saved (place : WaitingWrites.Apart d.R d.m id above (g :: rest) q) (hp : p ∈ above.dests) {u : Store} {t : Ty}
    (typed : typedAt d.R.tc u (d.R.rootTy (g :: rest) u) t p = true) : Settled q m'.store p := by
  have foot := dest_foot d.reached d.running h.suffix hp typed
  by_cases prot : p ∈ protectedDest d.R.tc b g.act above.dests
  · have away : q.overlaps p = false := by
      rcases place with ⟨w, hw, cover⟩ | off
      · have no := List.all_eq_true.mp (h.waits.allows w hw).2.2 p prot
        have no := ov_apart_of_covers (by simpa using no) (ov_covers_refl p) cover
        unfold Place.overlaps at no ⊢
        rw [Bool.or_comm]
        exact no
      · exact ov_overlaps_of_root fun same => off (by rw [same]; exact foot)
    exact ⟨protected_apart away, .inl away⟩
  obtain ⟨x, u', rfl, decl, prim⟩ := unprotected hp prot
  cases over : q.overlaps (Place.binding g.act x) with
  | false => exact ⟨protected_apart over, .inl over⟩
  | true =>
    have root : q.root = .binding g.act x := by
      by_cases same : q.root = (Place.binding g.act x).root
      · exact same
      · rw [ov_overlaps_of_root same] at over
        cases over
    have out : ∀ n, q.root ≠ .binding d.f.act n := by
      rw [root]
      exact (h.outside (Foot.own x)).own
    have typedQ : typedAt d.R.tc y.store (startTy d) ty q = true := by
      rw [EntriesTyped.typedAt_root (k.types out y.store).symm]
      exact k.write.typed
    have whole := h.primitive_whole decl prim root typedQ
    have address := k.write.address
    have declared : d.R.rootTy callers y.store (.binding g.act x) = some u' :=
      (k.types (h.outside (Foot.own x)).own _).trans (h.own_type decl)
    have value := k.write.value
    rw [whole] at address value ⊢
    have same : u' = ty := by
      simpa [RowEdit.addressTy, Place.binding, declared, RowEdit.route] using address
    refine ⟨protect fun _ => Nat.le_refl _, .inr fun w hw => ?_⟩
    rw [value] at hw
    obtain rfl := Option.some.inj hw
    exact RowOwners.primitive_quiet k.write.law prim (same ▸ k.write.fit)

omit h in
/-- The frames below `above` agree after the write, where the place written is
under one `above` may write or in no root they name. -/
theorem below : ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
    WaitingWrites.Apart d.R d.m id above rest q → SameMachine y.store m'.store above.act →
    (∀ p ∈ holes, Settled q m'.store p) →
    (d.R.valuedAt d.m).SuspendedAgree y callers (q :: holes) above rest →
    (d.R.valuedAt d.m).SuspendedAgree m' callers holes above rest
  | [], _, _, _, _, _, _, _ => by simp [Realized.SuspendedAgree]
  | g :: rest, holes, above, suffix, place, same, settled, old => by
    obtain ⟨fn, r, b, a, h, share, _, agree⟩ := callers_here k.stack k.before suffix
    simp only [Realized.SuspendedAgree, List.cons_append] at old ⊢
    obtain ⟨⟨fn₁, r₁, b₁, a₁, point₁, body₁, state₁, held⟩, waiting,
      ⟨⟨fn₂, r₂, b₂, a₂, point₂, body₂, state₂, inner⟩, ready⟩, older⟩ := old
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h point₁ body₁ state₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node h point₂ body₂ state₂
    have parts : rowsApartHeld d.m.store b₂ g.act = true ∧ heldWellFormed d.m.store g.act = true := by
      unfold frameAgrees at agree
      simp only [Bool.and_eq_true] at agree
      exact ⟨agree.1.2.1.1, agree.1.2.2⟩
    have dead : ∀ x, x ∉ a₂.live → q.root ≠ .binding g.act x := fun x out => dead_apart h.waits place out
    have kept : ∀ x, x ∉ a₂.live → m'.store.root? (.binding g.act x) = y.store.root? (.binding g.act x) :=
      fun x out => k.write.root_kept (dead x out)
    have same' : SameMachine y.store m'.store g.act := fun n special => kept n (h.machine_dead special)
    have settled' : ∀ p ∈ holes ++ above.dests, Settled q m'.store p := by
      intro p hp
      rcases List.mem_append.mp hp with hole | saved
      · exact settled p hole
      · obtain ⟨_, _, _, t, _, _, _, position⟩ := ready p saved
        exact k.saved h place saved (Bool.and_eq_true_iff.mp position).1
    have open' : ∀ z ∈ a₂.holders, z.invalid = none → ∀ w, y.store.root? (.binding g.act z.name) = some w →
        w.selectsInside q = false ∧ (holes ++ above.dests).all (fun p => !w.selectsInside p) = true := by
      intro z mem valid w root
      have all := inner z mem valid w root
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at all
      exact all
    refine ⟨⟨fn₂, r₂, b₂, a₂, point₂, body₂, state₂, ?_⟩, ?_,
      ⟨⟨fn₂, r₂, b₂, a₂, point₂, body₂, state₂, ?_⟩, ?_⟩, ?_⟩
    · exact k.frame h share dead (fun x row w root z hz =>
        entry_protects d.reached d.running h.suf h.order h.waits place parts.1 parts.2 row root hz)
        (fun z mem valid w root => (open' z mem valid w root).1) settled' held
    · obtain ⟨fn₃, r₃, fa, ja, point₃, pointA, waits⟩ := waiting
      have point₃ : d.R.nodeOf g.point = some (fn₃, r₃) := point₃
      rw [h.waits.point] at point₃
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point₃)
      have waits : waitsHeld d.R.tc d.R.prog d.R.pr y.store fn₂ r₂ g.act fa above.act above.dests = true := waits
      refine ⟨fn₂, r₂, fa, ja, point₂, pointA, ?_⟩
      change waitsHeld d.R.tc d.R.prog d.R.pr m'.store fn₂ r₂ g.act fa above.act above.dests = true
      cases bodyA : d.R.prog[fa]? with
      | none => simp [waitsHeld, h.waits.body, bodyA] at waits
      | some ba =>
        refine waits_same h.waits.body bodyA (Realized.ins_of_stateAt h.waits.body h.waits.state) same' k.write.nd
          (fun z mem valid => kept z.name (h.holder_dead share mem valid)) ?_ ?_ waits
        · rw [writes_same (b := ba) same]
          exact fun x hx => ⟨x, hx, ov_covers_refl x⟩
        · rw [writes_same (b := ba.structuralRow d.R.tc) same]
          exact fun x hx => ⟨x, hx, ov_covers_refl x⟩
    · intro z mem valid w root
      rw [kept z.name (h.holder_dead share mem valid)] at root
      exact (open' z mem valid w root).2
    · intro p hp
      obtain ⟨fa, ja, ba, t, pointA, bodyA, result, position⟩ := ready p hp
      refine ⟨fa, ja, ba, t, pointA, bodyA, result, ?_⟩
      have position : pendingPosition d.R.tc y.store (d.R.rootTy (g :: rest) y.store) t p = true := position
      change pendingPosition d.R.tc m'.store (d.R.rootTy (g :: rest) m'.store) t p = true
      rw [Realized.rootTy_store k.sequential (g :: rest) m'.store y.store]
      obtain ⟨typed, filled⟩ := Bool.and_eq_true_iff.mp position
      have out := h.outside (dest_foot d.reached d.running h.suffix hp typed)
      have eq : d.R.rootTy callers y.store p.root = d.R.rootTy (g :: rest) y.store p.root := by
        rw [k.types out.own, Realized.rootTy_store k.sequential (g :: rest) y.store d.m.store] at *
        exact suffix_root d.reached (Here.strand (d := d)) h.suf typed
      have safe := (settled' p (List.mem_append_right _ hp)).1
      refine Bool.and_eq_true_iff.mpr ⟨k.write.chain.typed safe typed, ?_⟩
      rw [← filled_root eq, k.write.chain.filled safe, filled_root eq]
      exact filled
    · exact below rest (holes ++ above.dests) g ((List.suffix_cons above _).trans suffix)
        (place.down h.waits (fun w hw => (h.waits.allows w hw).1) h.order) same' settled' older

end After

/-! ## The caller -/

namespace After
variable (k : After d (g :: rest) y m' q ty v) (h : Here d (g :: rest) above g rest fn r b a)
  (src : Source b g.act a.live d.m.store q)
include k h src

/-- A binding of the caller that holds the place written is live. -/
theorem source_dead (wf : heldWellFormed d.m.store g.act = true) {x : String} (out : x ∉ a.live) :
    q.root ≠ .binding g.act x := by
  intro root
  rcases src with ⟨e, _, _, z, hz, cover⟩ | ⟨x', root', live⟩ | ⟨o, root'⟩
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
    obtain ⟨u, typed, _⟩ := typed_binding root k.write.typed
    rw [root] at typed
    cases decl : b.decl? x with
    | none => simp [Realized.rootTy, stackRootTy, h.waits.point, h.waits.body, decl] at typed
    | some w =>
      obtain ⟨t, mode⟩ := w
      cases mode <;> simp [Realized.rootTy, stackRootTy, h.waits.point, h.waits.body, decl] at typed
      simp [Body.isOwn, decl]
  · rw [root] at root'
    cases root'

omit h in
/-- No entry target the caller's row reaches lies strictly inside the place
written. -/
theorem source_entries (apart : rowsApartHeld d.m.store b g.act = true)
    (wf : heldWellFormed d.m.store g.act = true) {x : String} (row : b.inRow x = true) {w : Held}
    (root : d.m.store.root? (.binding g.act (entryName x)) = some w) {z : Place} (hz : z ∈ w.targets.getD []) :
    Protected q z := by
  rcases src with ⟨e, he, writes, t, ht, cover⟩ | ⟨x', root', _⟩ | ⟨o, root'⟩
  · exact EntriesTyped.entry_protected apart wf row root hz he writes ht cover
  · exact EntriesTyped.protect_apart fun same =>
      ov_entry_outside (Bool.and_eq_true_iff.mp wf).1 x root z hz x' (same.symm.trans root')
  · obtain ⟨_, _, eq⟩ := k.write.root
    rw [root'] at eq
    cases eq

omit k in
/-- The place written is under one the caller may write, or in no root the
frames below it name. -/
theorem source_apart (state : ∀ o, q.root ≠ .state o) : WaitingWrites.Apart d.R d.m id g rest q := by
  rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, root, _⟩ | ⟨o, root⟩
  · exact .inl ⟨z, ⟨fn, r, b, h.waits.point, h.waits.body, WriteSource.entry_place he writes hz⟩, cover⟩
  · refine .inr fun foot => ?_
    rw [root] at foot
    obtain ⟨z, hz, _, le⟩ := foot
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt le ((List.pairwise_cons.mp h.order.acts).1 z hz).2)
  · exact (state o root).elim

end After

/-! ## The return -/

variable {R : Realized C P Ty} {m n : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

/-- The callee returns to a caller that waits at an update: the result is
written to the place the update saved, and every frame agrees after it. -/
theorem _root_.Kernel.Realized.StepFrom.updateReturn {j fi k next fa : Nat} {cb b : Body Ty} {node : Node Ty}
    {prev : Machine P} {sid : StrandId} {caller : Strand P} {site : Frame P} {post : Store}
    {events : List RowEvent} {entry : P} {args : List (String × Held)} {p : RPlace Ty} {as : List (Arg Ty)}
    {ws : List (RPlace Ty)} (h : R.StepFrom m s st n) (hseq : R.prog.sequential = true) (hp : st.pending = [])
    (hm : st.mode = .run) (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret [v]))
    (hd : f.dests = [q]) (hfn : R.nodeOf f.point = some (fn, j)) (hcb : R.prog[fn]? = some cb)
    (hpt : R.nodeOf g.point = some (fi, next)) (hed : next ∈ node.succ ∨ node.back = some next)
    (hb : R.prog[fi]? = some b) (hn : b.nodes[k]? = some node)
    (hrun : RunningFrame R.code R.env prev sid caller site) (hsp : R.nodeOf site.point = some (fi, k))
    (hact : site.act = g.act) (hres : R.result prev caller site = .ok post events (.call entry args [q] g.point))
    (kept : CallScope.EntriesFrom prev.store m.store g.act)
    (last : node.evs.getLast? = some (.update p fa as ws))
    (quiet : ∀ a x, q.root = .binding a x → CallerAct R a → ∀ w, store.get? q = some w → w.releaseWork = false) :
    R.AllAgree n := by
  obtain ⟨installed, control⟩ := h.returnControl hp hm hs hr
  rcases control with ⟨discard, _⟩ | ⟨q', v', hq, hv, put, trace, _⟩
  · rw [hd] at discard
    cases discard
  obtain rfl := (List.cons.inj (hq.symm.trans hd)).1
  obtain rfl := (List.cons.inj hv).1
  have reach := h.1
  have run := h.running hp hm hs
  have before := h.beforeRow hp hm hs
  obtain ⟨node', input, output, atNode, ordinary, state, out⟩ :=
    ExitOthers.row_node reach run hr (fun _ e => by cases e) hfn hcb
  have agrees : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) cb f.act [] [] input =
      true := by
    obtain ⟨fn', j', b', a', point', body', state', agree⟩ := before.1
    rw [hfn] at point'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
    rw [hcb] at body'
    obtain rfl := Option.some.inj body'
    rw [state] at state'
    obtain rfl := Option.some.inj state'
    exact agree
  let d : RowContext C P Ty :=
    { R, m, strand := s, st, f, fn, j, b := cb, node := node', input, output, store, events := evs
      ctl := .ret [v], reached := reach, running := run, point := hfn, body := hcb, atNode, ordinary, state, out
      result := hr, agrees, shared := Realized.shares_of_running h.2.2.2.2.1 run hfn hcb state
      history := h.2.2.2.2.2 }
  let ended := (m.afterRow st.id store evs).emit st.id (activationEnd (m.afterRow st.id store evs) f.act)
  let y := { ended with store := store.dropActivation f.act }
  obtain ⟨⟨o, track⟩, head, pending, older⟩ :=
    h.afterDrop hseq (y := y) suspendedFramesAgree hp hm hs hr rfl rfl
  rw [hd] at head pending older
  obtain ⟨fr, r, bg, a, here, share, L, agree⟩ :=
    callers_here (d := d) (callers := g :: fs) (above := f) (g := g) (rest := fs) hs before.2
      (by rw [← hs]; exact List.suffix_refl _)
  have point : R.nodeOf g.point = some (fr, r) := here.waits.point
  rw [hpt] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  have body : R.prog[fi]? = some bg := here.waits.body
  rw [hb] at body
  obtain rfl := Option.some.inj body
  have parts : rowsApartHeld m.store b g.act = true ∧ heldWellFormed m.store g.act = true := by
    unfold frameAgrees at agree
    simp only [Bool.and_eq_true] at agree
    exact ⟨agree.1.2.1.1, agree.1.2.2⟩
  have src : Source b g.act a.live m.store q' :=
    site_source reach hrun hsp hb hn hed hact hres kept last here.waits.state
      fun _ _ param row => entry_reference agree param row
  obtain ⟨⟨fr, r, bg, a', point, body, state', clear⟩, ready⟩ := pending
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node here point body state'
  obtain ⟨fa', ja, ba, t, pointA, bodyA, result, position⟩ := ready q' (by rw [hq]; exact List.mem_cons_self)
  have pointA : R.nodeOf f.point = some (fa', ja) := pointA
  rw [hfn] at pointA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pointA)
  have bodyA : R.prog[fn]? = some ba := bodyA
  rw [hcb] at bodyA
  obtain rfl := Option.some.inj bodyA
  have position : pendingPosition R.tc y.store (R.rootTy (g :: fs) y.store) t q' = true := position
  have typed := (Bool.and_eq_true_iff.mp position).1
  obtain ⟨t', v', result', hv', fit, _⟩ := h.received hp hm hs hr hfn hcb hq
  obtain rfl := Option.some.inj (result.symm.trans result')
  obtain rfl := (List.cons.inj hv').1
  have fixed : ∀ c, q'.root ≠ .constant c := by
    rcases src with ⟨e, he, writes, z, hz, cover⟩ | ⟨x, root, _⟩ | ⟨o, root⟩
    · intro c root
      have stack := reach.stack h.live h.2.2.1
      rw [hs, StackBelow] at stack
      have old := before.2
      rw [Realized.SuspendedAgree] at old
      exact writesNotConstant reach fs _ g _ old.2.2.2 stack.2.2.2 _ _ _ hpt hb z
        (WriteSource.entry_place he writes hz) c ((ov_covers_iff.mp cover).1.symm.trans root)
    · intro c eq
      rw [root] at eq
      cases eq
    · intro c eq
      rw [root] at eq
      cases eq
  have binding : ∃ i x, q'.root = .binding i x := by
    obtain ⟨u, some, _⟩ := typed_walk typed fixed
    cases root : q'.root with
    | binding i x => exact ⟨i, x, rfl⟩
    | constant c => exact (fixed c root).elim
    | state o =>
      rw [root, RowKept.state_untyped hseq] at some
      cases some
    | word o =>
      rw [root] at some
      simp [Realized.rootTy, stackRootTy] at some
    | frozen o =>
      rw [root] at some
      simp [Realized.rootTy, stackRootTy] at some
  have wf := reachableWellFormed C P R.code R.env m reach.2.2.1
  have clean : Reachability.Clean store := by
    have exec := hr
    unfold Realized.result at exec
    exact Reachability.Clean.row _ ⟨wf.2.1, activationIds_nodup reach.2.2.1⟩ exec
  have wf' := reachableWellFormed C P R.code R.env n (reach.2.2.1.tail (s := .strand s) h.2.2.2.1)
  obtain ⟨fr, r, bg, a', point, body, state', agreeY⟩ := head
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_node here point body state'
  have agreeY : frameAgrees R.tc (R.val m g) y.store y.trace (R.rootTy (g :: fs) y.store) bg g.act [q'] [] a' =
      true := agreeY
  have recOn : ended.record = true := by
    simp [ended, Machine.emit, afterRow_record h.2.1.1]
  have empty : ∀ w, y.store.get? q' = some w → w.releaseWork = false := by
    intro w value
    obtain ⟨i, x, root⟩ := binding
    obtain ⟨u, declared, _⟩ := typed_binding root typed
    rw [root] at declared
    rcases declaring declared with ⟨k, mem, act⟩ | lent
    rotate_left
    · refine quiet i x root (StackOrder.callerAct_of_typed reach lent) w ?_
      cases held : (store.dropActivation f.act).root? q'.root with
      | none =>
        rw [show y.store.get? q' = none from FrameStep.get?_of_root?_none held] at value
        cases value
      | some u =>
        rw [← show y.store.get? q' = store.get? q' from
          FrameStep.get?_of_root (held.trans (Store.root?_of_dropActivation held).symm)]
        exact value
    rw [← act] at root
    rcases List.mem_cons.mp mem with eq | mem
    · rw [eq] at root
      exact hole_owned agreeY (List.mem_singleton_self _) root value
    · exact hole_quiet fs [q'] g (List.mem_singleton_self _) older k mem root value
  have after : After d (g :: fs) y n q' t v :=
    { sequential := hseq
      stack := hs
      before := before.2
      store := rfl
      nd := (clean.drop f.act).1
      empty
      write :=
        { law := RowEdits.lawful d.toRowRun
          put
          root := binding
          position
          fit
          ranges := ExitOthers.rangesWellFormed_of_frameAgrees agreeY
          nd := wf'.2.1
          recorded := fun x w ts held targets => (track.refs x w ts held targets).2
          trace := ⟨st.id, ended.originOf st.id,
            resultTrace (ended := ended) (m' := n) (s := st.id) (d := q') recOn trace⟩ } }
  have dead : ∀ x, x ∉ a'.live → q'.root ≠ .binding g.act x := fun _ out =>
    after.source_dead here src parts.2 out
  have same : SameMachine y.store n.store g.act := fun x special =>
    after.write.root_kept (dead x (here.machine_dead special))
  refine h.resumeVal hseq hs installed
    ⟨_, _, _, _, here.waits.point, here.waits.body, here.waits.state, ?_⟩ ?_
  · exact after.frame here share dead
      (fun _ row _ root _ hz => after.source_entries src parts.1 parts.2 row root hz)
      (fun z mem valid w root => by simpa using clear z mem valid w root) (fun _ mem => by cases mem) agreeY
  · exact after.below fs [] g ((List.suffix_cons f _).trans (by rw [← hs]; exact List.suffix_refl _))
      (After.source_apart here src fun o eq => by
        obtain ⟨_, _, root⟩ := binding
        rw [eq] at root
        cases root) same (fun _ mem => by cases mem) older

end UpdateReturn
end Kernel
