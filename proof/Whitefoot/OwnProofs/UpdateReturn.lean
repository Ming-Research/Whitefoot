import Whitefoot.OwnProofs.CallReturn
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.UpdateTarget

/-!
# The write of a returned result (#1674, #1797)

The callee's activation ends and its result is written to the place the
caller's call or update saved. Before the write every frame of the caller's
stack agrees but at that place (`ReturnStep.popped`). The write is one edit, a
chain of length one (`StoreEdits.Chain`), so `WaitingKept.Carries` gives each
frame's agreement after it, and `CallFill.fill` closes the hole.

A frame asks three facts of the place: it is in no binding of the frame that is
not live, it is no proper ancestor of an entry target the frame's row
reaches, and it covers no key set a valid reference of the frame depends on.
The caller has the first two from its own row (`Source`), and each
frame below from the condition it waits under, passed down the stack
(`WaitingWrites.Apart`). The third holds of every frame
(`SavedKeys.callers_clear`).

The callers declare the types of the roots they name as the whole stack did
before the pop: a state's type comes from the binding of an open statement,
and the running frame holds none for a state they name (`callers_type`).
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
  closed : RowEdit.ClosedTypes rt
  put : s.put q (some (.owned v)) = some t
  fixed : ∀ c, q.root ≠ .constant c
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
  obtain ⟨_, get, work⟩ := RowOwners.backed_work live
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
      rcases cover_one cover with above | here
      · rw [off] at above; cases above
      · rw [here]; exact Nat.le_refl _
    · obtain rfl : o = o' := Option.some.inj ho
      exact off

namespace Write
variable (h : Write tc rt s t tr tr' q ty v)
include h

theorem typed : typedAt tc s rt ty q = true := (Bool.and_eq_true_iff.mp h.position).1

theorem unfrozen : q.root.isFrozen = false := pending_unfrozen h.position

theorem top : (rt q.root).isSome = true := RowEdit.typedAt_some h.fixed h.unfrozen h.typed

theorem address : RowEdit.addressTy tc s rt q = some ty := CallFill.address_of_typed h.fixed h.top h.typed

theorem value : t.get? q = some (.owned v) := StateProof.get?_put_self h.put

theorem chain : Chain (around q) tc rt s t :=
  .step .refl {
    edit := .inr ⟨_, h.put⟩
    wf := h.ranges
    fixed := h.fixed
    unfrozen := h.unfrozen
    protect := fun _ kept => kept
    clear := fun _ apart => apart
    under := fun _ _ _ => ⟨q, List.mem_singleton_self _, ov_covers_refl q, ty, h.typed⟩
    form := .inr (.inl ⟨ty, h.address⟩)
    closed := h.closed }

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
  refine CallFill.address_of_typed (fun c eq => h.fixed c ?_) (by rw [← (ov_covers_iff.mp cover).1]; exact h.top) typed
  exact (ov_covers_iff.mp cover).1.trans eq

/-- A kept descriptor word keeps its value: the write is at a part of a type. -/
theorem word_fits {u : Ty} {L : List Place} (kept : Protected q z) (word : wordTyped tc s rt u z = true)
    (old : holdsFitExcept tc s u z (q :: L) = true) : holdsFitExcept tc t u z L = true := by
  cases ended : (exemptUnder z L).contains [] with
  | true => exact holdsFit_of_exempt ended
  | false =>
  have off : q.covers z = false := by
    refine Bool.eq_false_iff.mpr fun cover => ?_
    obtain rfl := same_of_protected cover kept
    have none := RowEdit.wordPos_untyped (RowHeldFit.wordPos_of_typed h.fixed word)
    rw [h.address] at none
    cases none
  have open' : (exemptUnder z (q :: L)).contains [] = false := by
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨l, mem, cover⟩ := RowHeldFit.covers_of_exempt bad
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [off] at cover
      cases cover
    · rw [RowKept.exempt mem cover] at ended
      cases ended
  obtain rfl := wordTyped_ty word
  obtain ⟨w, value, leaf⟩ := RowHeldFit.word_head_same h.law old open'
  have head := RowKept.Edit.head (.inr ⟨_, h.put⟩) (q := z) (by rw [off]; simp)
  rw [value] at head
  have value' := leaf _ head
  have moved := RowHeldFit.word_fit_any h.law L old open'
  unfold holdsFitExcept at moved ⊢
  rw [value] at moved
  rw [value']
  exact moved

/-- A reference stays valid where the write is above none of what it selects
and covers no key set it depends on. -/
theorem valid {r : Root} {w : Held} {ts : List Place} (held : s.root? r = some w) (targets : w.targets = some ts)
    (kept : ∀ x ∈ ts, Protected q x) (base : ∀ o ∈ w.base, q.covers o = false)
    (keys : ∀ o ∈ w.selectors, q.covers o = false) (old : refValid tr r = true) :
    refValid tr' r = true := by
  obtain ⟨i, last⟩ := h.recorded r w ts held targets
  obtain ⟨x, a, rfl⟩ := h.trace
  refine Creation.valid_push last old _ (by simp [Creation.last_push, Creation.written]) ?_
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
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp range
        exact base b (Option.mem_toList.mp hb)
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
    rcases cover_one cover with above | here
    · rw [keys z mem valid w root o ho] at above
      cases above
    · rw [here]
      exact Nat.le_refl _
  valid z mem valid ref := by
    obtain ⟨w, known⟩ := known z mem valid
    obtain ⟨kept, _, base⟩ := clear_targets h.ranges known h.address (clear z mem valid _ known.1)
    exact h.valid known.1 known.2.1 kept base (keys z mem valid _ known.1) ref
  fit _ _ kept typed old := h.fits kept typed old
  word _ _ kept word old := h.word_fits kept word old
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

/-- A place the frame above saves for its return is apart from one it may
write, or both are one whole binding of a primitive type. -/
theorem saved_apart (stack : d.st.frames = d.f :: callers) (store : y.store = d.store.dropActivation d.f.act)
    (h : Here d callers above g rest fn r b a) (place : WaitingWrites.Apart d.R d.m id above (g :: rest) q)
    (hp : p ∈ above.dests) (nf : p.root.isFrozen = false) {u : Store} {t : Ty}
    (typed : typedAt d.R.tc u (d.R.rootTy (g :: rest) u) t p = true)
    (written : typedAt d.R.tc y.store (d.R.rootTy callers y.store) ty q = true) :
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
    have out : RowEdits.Outside d q.root := by
      rw [root]
      exact h.outside (Foot.own x)
    have typedQ : typedAt d.R.tc y.store (startTy d.toRowContext) ty q = true := by
      rw [EntriesTyped.typedAt_root (ended_types stack store out).symm]
      exact written
    exact .inr ⟨x, u', rfl, h.primitive_whole decl prim root (placeTyped_of_typed typedQ), decl, prim⟩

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

/-- The frame agrees after the write, where the place written is in none of its
bindings that is not live and no proper ancestor of an entry target it
reaches. -/
theorem frame (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a = true)
    (dead : ∀ x, x ∉ a.live → q.root ≠ .binding g.act x)
    (entries : ∀ x, b.inRow x = true → ∀ w, d.m.store.root? (.binding g.act (entryName x)) = some w →
      ∀ z ∈ w.targets.getD [], Protected q z)
    (clear : ∀ z ∈ a.holders, z.invalid = none → ∀ w, y.store.root? (.binding g.act z.name) = some w →
      w.selectsInside q = false)
    (settled : ∀ p ∈ L, Settled q m'.store p)
    (old : frameAgrees d.R.tc (d.R.val d.m g) y.store y.trace (d.R.rootTy callers y.store) b g.act (q :: L) [] a =
      true) :
    frameAgrees d.R.tc (d.R.val d.m g) m'.store m'.trace (d.R.rootTy callers m'.store) b g.act L [] a = true := by
  rw [k.wrote_types fun _ hx => hx]
  have owners : ownersLive y.store b g.act (q :: L) [] a = true := by
    unfold frameAgrees at old
    simp only [Bool.and_eq_true] at old
    exact old.1.1.2
  refine (k.write.carries (unprepared_same (k.machine h) k.nd h.waits.unprepared) (fun x live => h.live_own live)
    (fun x special => h.machine_dead special)
    (fun x u decl => (k.types (h.outside (Foot.own x))).trans (h.own_type decl)) h.resolved (k.named h) dead
    (fun x row w root z hz => entries x row w ?_ z hz) (fun z mem valid => k.known h share mem valid) clear
    (fun z mem valid w root => k.keys g (h.low g List.mem_cons_self) fn r b a h.waits.point h.waits.body h.waits.state
      z mem valid w root) ?_).agrees old
  · rw [← root]
    exact (k.machine h _ (Creation.entry_machine x)).symm
  · intro p hp x root w value
    rcases (settled p hp).2 with away | quiet
    · rw [k.write.chain.value away] at value
      have was := List.all_eq_true.mp (Bool.and_eq_true_iff.mp owners).2 p (List.mem_cons_of_mem _ hp)
      simpa [root, value] using was
    · exact quiet w value

/-- A place the frame above saves for its return is settled. -/
theorem saved (place : WaitingWrites.Apart d.R d.m id above (g :: rest) q) (hp : p ∈ above.dests)
    (nf : p.root.isFrozen = false) {u : Store} {t : Ty}
    (typed : typedAt d.R.tc u (d.R.rootTy (g :: rest) u) t p = true) : Settled q m'.store p := by
  rcases saved_apart k.stack k.store h place hp nf typed k.write.typed with away | ⟨x, u', rfl, whole, decl, prim⟩
  · exact ⟨protected_apart away, .inl away⟩
  have address := k.write.address
  have declared : d.R.rootTy callers y.store (.binding g.act x) = some u' :=
    (k.types (h.outside (Foot.own x))).trans (h.own_type decl)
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
        exact k.saved h place saved (pending_unfrozen position) (Bool.and_eq_true_iff.mp position).1
    have open' : ∀ z ∈ a₂.holders, z.invalid = none → ∀ w, y.store.root? (.binding g.act z.name) = some w →
        w.selectsInside q = false ∧ (holes ++ above.dests).all (fun p => !w.selectsInside p) = true := by
      intro z mem valid w root
      have all := inner z mem valid w root
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at all
      exact all
    refine ⟨⟨fn₂, r₂, b₂, a₂, point₂, body₂, state₂, ?_⟩, ?_,
      ⟨⟨fn₂, r₂, b₂, a₂, point₂, body₂, state₂, ?_⟩, ?_⟩, ?_⟩
    · exact k.frame h share dead (fun x row w root z hz =>
        entry_protects d.reached d.running h.suf h.order h.waits place
          (RowEdit.ClosedTypes.outside (fun _ => rfl) k.write.address) parts.1 parts.2 row root hz)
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
      rw [k.wrote_types h.low]
      obtain ⟨typed, both⟩ := Bool.and_eq_true_iff.mp position
      obtain ⟨filled, both⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨last, nf⟩ := Bool.and_eq_true_iff.mp both
      have out := h.outside (dest_foot d.reached d.running h.suffix hp (pending_unfrozen position) typed)
      have eq : d.R.rootTy callers y.store p.root = d.R.rootTy (g :: rest) y.store p.root := by
        have typed := typed
        rw [k.low_types h.low] at typed ⊢
        rw [k.types out]
        exact suffix_root d.reached (Here.strand (d := d)) h.suf typed
      have safe := (settled' p (List.mem_append_right _ hp)).1
      refine Bool.and_eq_true_iff.mpr ⟨k.write.chain.typed safe typed,
        Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨(k.write.chain.last safe).trans last, nf⟩⟩⟩
      rw [← filled_root eq, k.write.chain.filled safe, filled_root eq]
      exact filled
    · exact below rest (holes ++ above.dests) g ((List.suffix_cons above _).trans suffix)
        (place.down h.waits (fun w hw => (h.waits.allows w hw).1) h.order) same' settled' older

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
