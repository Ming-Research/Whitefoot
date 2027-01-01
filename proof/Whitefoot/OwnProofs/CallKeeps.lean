module

public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.OwnProofs.CallMoves
public import Whitefoot.OwnProofs.CallSpares
public import Whitefoot.OwnProofs.FrozenFrames

/-!
# A call keeps the references of its caller (#2135)

A binding of the caller holds a reference that is valid after the calling node.
The callee may write under a place the reference selects, and it may write a
whole place that lies above none of them. It ends the reference by neither. This
module follows the reference from the machine after the calling step to the one
after the callee's return (`Tracked`): its binding still holds it, and no event
since ended it.

Which writes of the call lie strictly above a place `z` the reference names
(`Names`) is settled in two ways. Either no place the call's row selects lies
there, or `z` has a position in the declared types of the frames that wait
(`Formed`), and then no write at a primitive type lies above it, while the
other writes lie under the structural entries of the callee's row, which the
waiting condition keeps off `z`. A place in a frozen value needs neither: no step
writes the value while a handle names it, and the reference keeps the handle it
was formed through [SHARE-1].
-/

@[expose] public section


namespace Kernel
namespace CallKeeps

open RowKept StoreEdits RowEdits CallWrites
open FrameStep (Edits WrittenAt)
open StepCounts (stepEvents_append)
open WaitingWrites (Foot)
open Strands (setL strandAt strandAt_setL_self strandAt_setL_other)
open StateHeld (Opened)
open StrandLocal (EvApart Handled)

/-! ## The places a reference names -/

/-- A place whose proper ancestors a call may not replace if the reference `v` is
to stay valid: one it selects, or the slots of its range's base or of a key set
it depends on. -/
def Names (v : Held) (z : Place) : Prop :=
  z ∈ v.targets.getD [] ∨ ∃ y ∈ v.support.places, z = y.below [Layout.slots]

/-- The root of a place a reference names is that of one it records. -/
theorem names_named {v : Held} {z : Place} (named : Names v z) : ∃ y ∈ v.named, z.root = y.root := by
  rcases named with hq | ⟨y, hy, rfl⟩
  · exact ⟨z, List.mem_append_left _ (List.mem_append_left _ hq), rfl⟩
  · refine ⟨y, ?_, rfl⟩
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨ob, hob, rfl⟩ := List.mem_map.mp hy
      have base : v.base = some ob := Option.mem_toList.mp hob
      refine List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr ?_))
      show v.base.map RunBase.toPlace = some ob.toPlace
      rw [base]
      rfl
    · exact List.mem_append_right _ hy

section Positions
variable {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt rt' : Root → Option Ty} {p z : Place}

/-- A place with a position in the declared types: at a typed address, a part of
a storage, the slots of a live key set or handle, or a descriptor word. -/
def Formed (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (z : Place) : Prop :=
  (∃ t, RowEdit.addressTy tc s rt z = some t) ∨
    (∃ b i t, z = b.below [i] ∧ RowEdit.storageAt tc s rt b = some t) ∨
    (∃ y t, z = y.below [Layout.slots] ∧ RowEdit.addressTy tc s rt y = some t ∧ tc.selects t = true ∧
      EntryKeys.Backed s y) ∨
    RowEdit.wordPos tc s rt z = true

/-- The root of a formed place has a declared type. -/
theorem Formed.root (h : Formed tc s rt z) : ∃ T, rt z.root = some T := by
  rcases h with ⟨t, address⟩ | ⟨b, i, t, rfl, storage⟩ | ⟨y, t, rfl, address, _⟩ | word
  · exact RowHeldFit.root_typed address
  · exact RowHeldFit.root_typed (q := b) (RowEdit.storage_facts storage).1
  · exact RowHeldFit.root_typed (q := y) address
  · obtain ⟨b, ws, t, rfl, _, address⟩ := wordPos_iff.mp word
    exact RowHeldFit.root_typed (q := b) address

/-- A place is formed in any store that holds the same in its root. -/
theorem Formed.congr (h : Formed tc s rt z) (store : s.root? z.root = u.root? z.root) (types : rt z.root = rt' z.root) :
    Formed tc u rt' z := by
  rcases h with ⟨t, address⟩ | ⟨b, i, t, rfl, storage⟩ | ⟨y, t, rfl, address, key, backed⟩ | word
  · exact .inl ⟨t, (RowOperands.addressTy_congr store types).symm.trans address⟩
  · exact .inr (.inl ⟨b, i, t, rfl, (RowOperands.storageAt_congr (q := b) store types).symm.trans storage⟩)
  · refine .inr (.inr (.inl ⟨y, t, rfl, (RowOperands.addressTy_congr (q := y) store types).symm.trans address, key, ?_⟩))
    exact (congrArg selectorBacked (FrameStep.get?_of_root (q := y) store.symm)).trans backed
  · obtain ⟨b, ws, t, rfl, path, address⟩ := wordPos_iff.mp word
    exact .inr (.inr (.inr (wordPos_iff.mpr
      ⟨b, ws, t, rfl, path, (RowOperands.addressTy_congr (q := b) store types).symm.trans address⟩)))

/-- A write that replaces no proper ancestor of a formed place leaves it formed. -/
theorem Formed.put (h : Formed tc s rt z) {w : Option Held} (put : s.put p w = some u) (away : Protected p z) :
    Formed tc u rt z := by
  have clear : ∀ {q : Place} {i : Nat} {l : Path}, z = q.below (i :: l) → p.covers q = false := fun {q i l} eq =>
    not_covers away (by rw [eq]; exact ov_covers_below q _) (by rw [eq]; exact below_lt)
  have safe : ∀ {q : Place} {i : Nat} {l : Path}, z = q.below (i :: l) →
      p.covers q = true → q.path.length ≤ p.path.length := fun eq cover => by
    rw [clear eq] at cover
    cases cover
  rcases h with ⟨t, address⟩ | ⟨b, i, t, eq, storage⟩ | ⟨y, t, eq, address, key, backed⟩ | word
  · refine .inl ⟨t, (RowEdit.addressTy_put put fun cover => ?_).trans address⟩
    exact Nat.le_of_not_lt fun lt => away p cover lt (ov_covers_refl p)
  · exact .inr (.inl ⟨b, i, t, eq, (RowEdit.storageAt_put put (safe eq)).trans storage⟩)
  · refine .inr (.inr (.inl ⟨y, t, eq, (RowEdit.addressTy_put put (safe eq)).trans address, key, ?_⟩))
    have head : SameHead (s.get? y) (u.get? y) :=
      Edit.head (p := p) (.inr ⟨w, put⟩) (Bool.eq_false_iff.mp (clear eq))
    exact head.backed_eq.trans backed
  · obtain ⟨b, ws, t, eq, path, address⟩ := wordPos_iff.mp word
    obtain ⟨i, rest, rfl, _⟩ := wordPath_head path
    exact .inr (.inr (.inr (wordPos_iff.mpr
      ⟨b, _, t, eq, path, (RowEdit.addressTy_put put (safe eq)).trans address⟩)))

/-- So do any number of writes. -/
theorem Formed.edits {S : Place → Option Held → Prop} (h : Formed tc s rt z) (edits : Edits S z.root s u)
    (away : ∀ p w, S p w → Protected p z) : Formed tc u rt z := by
  induction edits with
  | refl => exact h
  | put _ here _ put ih => exact ih.put put (away _ _ here)
  | same _ eq ih => exact ih.congr eq.symm rfl

end Positions

/-- A root no write is at keeps its value. -/
theorem edits_none {S : Place → Option Held → Prop} {r : Root} {s t : Store} (edits : Edits S r s t)
    (off : ∀ p w, S p w → p.root ≠ r) : t.root? r = s.root? r := by
  induction edits with
  | refl => rfl
  | put _ here root _ _ => exact (off _ _ here root).elim
  | same _ eq ih => exact eq.trans ih

/-- What a value's head decides stays where no write lies at or above the
value. -/
theorem heads_kept {q : Place} {Q : Option Held → Prop} (stable : ∀ a b, SameHead a b → Q a → Q b) {s u : Store}
    (edits : Edits (fun p _ => Protected p (q.below [Layout.slots])) q.root s u) (old : Q (s.get? q)) :
    Q (u.get? q) := by
  induction edits with
  | refl => exact old
  | put _ away _ put ih =>
    exact stable _ _ (Edit.head (.inr ⟨_, put⟩)
      (Bool.eq_false_iff.mp (not_covers away (ov_covers_below q _) below_lt))) ih
  | same _ eq ih =>
    rw [FrameStep.get?_of_root eq]
    exact ih

/-- A place under one that replaces no proper ancestor of `z` replaces none. -/
theorem protected_under {c p z : Place} (h : Protected c z) (cover : c.covers p = true) : Protected p z :=
  fun r above lt hit => h r above lt (ov_covers_trans cover hit)

/-! ## A machine of the call -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' n : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {ctl : Control P}
  {w : Ongoing R} {S : Place → Prop} {r₀ : Root} {v : Held} {ts : List Place} {z : Place}

/-- What stays true of the reference `v` in the binding `r₀` of a frame that waits
below the call: the call selects no place in the binding, `v` names places in
roots those frames name or in frozen values, and the call selects none in a
statement binding of theirs. -/
structure Fixed (w : Ongoing R) (r₀ : Root) (v : Held) (ts : List Place) : Prop where
  targets : v.targets = some ts
  waiting : ∃ k ∈ w.below, ∃ x, r₀ = .binding k.act x
  old : w.Old r₀
  free : ∀ c, w.chosen c → c.root ≠ r₀
  roots : ∀ z, Names v z → z.root.isFrozen = false → w.Old z.root ∧ Foot R w.below z.root
  binders : ∀ k ∈ w.below, ∀ fk jk bk, R.nodeOf k.point = some (fk, jk) → R.prog[fk]? = some bk →
    ∀ x ∈ bk.atomicBinders, w.Old (.binding k.act x) ∧ ∀ c, w.chosen c → c.root ≠ .binding k.act x

omit [Code C P] [DecidableEq Ty] in
theorem Fixed.atNumber (fixed : Fixed w r₀ v ts) (k : Nat) (le : w.call.act.2 ≤ k) :
    Fixed (w.atNumber k le) r₀ v ts :=
  ⟨fixed.targets, fixed.waiting, fixed.old, fixed.free, fixed.roots, fixed.binders⟩

/-- At a machine of the call the binding `r₀` holds the reference `v`, and it is
valid, with the handles it was formed through live. Of each place `v` names
outside the frozen values, no place the call selects lies strictly above
it, or it is formed and none the structural entries of the callee select does
(`S`). No place a frame of the call writes on its return, or a host call the
call's strand waits on names, is in the binding, or lies strictly above a place
`v` names. -/
structure Tracked (w : Ongoing R) (S : Place → Prop) (r₀ : Root) (v : Held) (m : Machine P) : Prop where
  during : w.At m
  within : CallScope.Within S (w.body.structuralRow R.tc) w.call.act m.store
  root : m.store.root? r₀ = some v
  valid : refValid m.trace r₀ = true
  live : selectorRootsLive R.lent m.store v = true
  standing : ∀ z, Names v z → Standing z.root m.store
  kept : ∀ z, Names v z → z.root.isFrozen = false → (∀ c, w.chosen c → Protected c z) ∨
    Formed R.tc m.store (R.rootTy w.below m.store) z ∧ ∀ c, S c → Protected c z
  saved : ∀ y, m.strand? w.call.strand = some y → ∀ up, y.frames = up ++ w.below → ∀ k ∈ up, ∀ d ∈ k.dests,
    d.root ≠ r₀ ∧ ∀ z, Names v z → Protected d z
  hosts : ∀ y, m.strand? w.call.strand = some y → ∀ k d ws p u, y.mode = .host k d ws p u → ∀ q ∈ d :: ws,
    q.root ≠ r₀ ∧ ∀ z, Names v z → Protected q z

omit [DecidableEq Ty] in
/-- A frozen value the reference names is one a stored handle names. -/
theorem Tracked.handled (t : Tracked w S r₀ v m) (caller : Anchors.LentIn R.lent m.store) (named : Names v z)
    (inside : z.root.isFrozen = true) :
    Handled m.store z.root := by
  obtain ⟨y, mem, same⟩ := names_named named
  cases eq : z.root with
  | frozen o =>
    obtain ⟨p, held⟩ := Anchors.object_held caller t.live mem (same.symm.trans eq)
    exact ⟨o, p, rfl, held⟩
  | _ => rw [eq] at inside; cases inside

omit [Code C P] [DecidableEq Ty] in
/-- A place outside the frozen values lies above none in one. -/
private theorem protect_frozen {q : Place} (nf : q.root.isFrozen = false) (inside : z.root.isFrozen = true) :
    Protected q z :=
  EntriesTyped.protect_apart fun same => by
    rw [same, inside] at nf
    cases nf

/-- The row of a frame of the call keeps each place the reference names outside
the frozen values: the
running row's writes leave every proper ancestor of it. -/
theorem Tracked.row_kept (d : RowDone C P Ty) {w : Ongoing d.R} (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v d.m)
    (strand : d.strand = w.call.strand) (stack : d.st.frames = d.f :: callers) (named : Names v z)
    (nf : z.root.isFrozen = false) : (WaitingKept.limits d).kept z := by
  have reach : d.R.Reached d.m := d.toRowContext.reached
  have found : d.m.strand? w.call.strand = some d.st := by
    rw [← strand]
    exact d.running.2.2.1
  obtain ⟨above, g, shape, act, point, _, _⟩ := t.during.parts found
  have order := WaitingWrites.order_of reach d.running.2.1 d.running.2.2.1
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some found
  have low : w.below <:+ d.st.frames := by
    rw [shape]
    exact ⟨above ++ [g], by simp⟩
  rw [stack] at shape order
  obtain ⟨later, _⟩ := front_order shape order.acts
  obtain ⟨old, foot⟩ := fixed.roots z named nf
  refine ⟨WaitingWrites.foot_outside d stack (foot.mono later), ?_⟩
  have agrees := (SharesKept.agrees_top d.history.agree d.running stack d.point d.body d.state).2
  rcases t.kept z named nf with all | ⟨formed, some⟩
  · refine .inl fun p entry _ => ?_
    by_cases root : p.root = z.root
    · obtain ⟨c, hc, over⟩ := origin_allowed d w stack ⟨shape, act, point⟩ t.during.body t.during.live.1
        (let ⟨e, mem, writes, q, selected, cover⟩ := entry; .entry e mem writes q selected cover)
        (by rw [root]; exact old)
      exact protected_under (all c hc) over
    · exact EntriesTyped.protect_apart root
  · obtain ⟨T, type⟩ := formed.root
    have types := type.trans (WaitingKept.root_suffix reach mem low type).symm
    have shaped : Shaped d z := by
      rcases formed.congr rfl types with address | storage | ⟨y, t, eq, address, key, _⟩ | word
      · exact .inl address
      · exact .inr (.inl storage)
      · exact .inr (.inr (.inl ⟨y, t, eq, address, key⟩))
      · exact .inr (.inr (.inr word))
    refine .inr ⟨shaped, fun p entry _ => ?_⟩
    by_cases root : p.root = z.root
    · obtain ⟨q, hq, over⟩ := WaitingWrites.entry_writes (view := WaitingWrites.parts d.R) entry
      obtain ⟨c, hc, above⟩ := writes_under (view := WaitingWrites.parts d.R)
        (fun wait q hq => (wait.structural q hq).1) reach t.during.body t.within act point above shape order agrees
        hq over (by rw [root]; exact old)
      exact protected_under (some c hc) above
    · exact EntriesTyped.protect_apart root

/-- A place the row of a frame of the call saves for a call's result is not in the
reference's binding, and lies strictly above no place the reference names. -/
theorem Tracked.row_dest (d : RowDone C P Ty) {w : Ongoing d.R} (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v d.m)
    (strand : d.strand = w.call.strand) (stack : d.st.frames = d.f :: callers) {q : Place}
    (hq : q ∈ d.ctl.pendingDest) : q.root ≠ r₀ ∧ ∀ z, Names v z → Protected q z := by
  have reach : d.R.Reached d.m := d.toRowContext.reached
  have found : d.m.strand? w.call.strand = some d.st := by
    rw [← strand]
    exact d.running.2.2.1
  obtain ⟨above, g, shape, act, point, _, _⟩ := t.during.parts found
  rw [stack] at shape
  have writes := WaitingWrites.entry_not_constant d stack
    (SharesKept.agrees_top d.history.agree d.running stack d.point d.body d.state).2
  constructor
  · intro same
    obtain ⟨c, hc, over⟩ := origin_allowed d w stack ⟨shape, act, point⟩ t.during.body t.during.live.1
      (dest_origin d hq) (by rw [same]; exact fixed.old)
    exact fixed.free c hc ((ov_covers_iff.mp over).1.symm.trans same)
  intro z named
  by_cases inside : z.root.isFrozen = true
  · exact protect_frozen (d.pendingUnfrozen hq) inside
  have nf : z.root.isFrozen = false := Bool.eq_false_iff.mpr inside
  have kept := t.row_kept d fixed strand stack named nf
  by_cases root : q.root = z.root
  case neg => exact EntriesTyped.protect_apart root
  have out : Outside d q.root := by
    rw [root]
    exact kept.1
  rcases t.kept z named nf with all | ⟨formed, _⟩
  · obtain ⟨c, hc, over⟩ := origin_allowed d w stack ⟨shape, act, point⟩ t.during.body t.during.live.1
      (dest_origin d hq) (by rw [root]; exact (fixed.roots z named nf).1)
    exact protected_under (all c hc) over
  refine protect fun cover => Nat.le_of_not_lt fun lt => ?_
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some found
  have low : w.below <:+ d.st.frames := ⟨above ++ [g], by rw [stack, shape]; simp⟩
  obtain ⟨T, type⟩ := formed.root
  have types := type.trans (WaitingKept.root_suffix reach mem low type).symm
  rcases formed.congr (rt' := startTy d.toRowContext.toInput) rfl types with
    ⟨t, address⟩ | ⟨b, i, t, rfl, storage⟩ | ⟨y, t, rfl, address, key, backed⟩ | word
  · exact dest_above (WaitingKept.respects d) writes hq out kept cover lt address cover (.inr lt)
  · obtain ⟨address, plain, _⟩ := RowEdit.storage_facts storage
    refine dest_above (WaitingKept.respects d) writes hq out kept cover lt address
      ((cover_one cover).resolve_right fun eq => ?_) (.inl plain)
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  · have top : q.covers y = true := (cover_one cover).resolve_right fun eq => by
      rw [eq] at lt
      exact Nat.lt_irrefl _ lt
    have still : EntryKeys.Backed d.store y :=
      (WaitingKept.chain d).sameHead kept (ov_covers_below y _) below_lt (Q := fun h => selectorBacked h = true)
        (fun same old => same.backed_eq.trans old) backed
    rcases SavedKeys.dest_quiet reach d.history d.running stack d.ran hq with ⟨x, eq⟩ | quiet
    · exact out.own x (congrArg Place.root eq)
    · rw [quiet y still] at top
      cases top
  · obtain ⟨c, ws, T, rfl, path, address⟩ := wordPos_iff.mp word
    obtain ⟨plain, ⟨i, rfl, _⟩ | ⟨n, e, rfl, el, keyed⟩⟩ := wordPath_shape path
    · refine dest_above (WaitingKept.respects d) writes hq out kept cover lt address
        ((cover_one cover).resolve_right fun eq => ?_) (.inl plain)
      rw [eq] at lt
      exact Nat.lt_irrefl _ lt
    · rw [below_two] at cover lt kept
      have over := (cover_one cover).resolve_right fun eq => by
        rw [eq] at lt
        exact Nat.lt_irrefl _ lt
      rcases cover_one over with above | rfl
      · exact dest_above (WaitingKept.respects d) writes hq out kept cover lt address above (.inl plain)
      · exact dest_table (WaitingKept.respects d) writes hq out kept cover lt address plain el keyed.1

/-- So for the places a host call names that the row of a frame of the call makes:
the outcome's is one the row saves, and the host writes the others whole, at
their types. -/
theorem Tracked.row_host (d : RowDone C P Ty) {w : Ongoing d.R} (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v d.m)
    (strand : d.strand = w.call.strand) (stack : d.st.frames = d.f :: callers) {name : String} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    (ctl : d.ctl = .host name args waits dest writes next) {q : Place} (hq : q ∈ dest :: writes) :
    q.root ≠ r₀ ∧ ∀ z, Names v z → Protected q z := by
  rcases List.mem_cons.mp hq with rfl | mem
  · exact t.row_dest d fixed strand stack (by rw [ctl]; exact List.mem_singleton_self _)
  have reach : d.R.Reached d.m := d.toRowContext.reached
  have found : d.m.strand? w.call.strand = some d.st := by
    rw [← strand]
    exact d.running.2.2.1
  obtain ⟨above, g, shape, act, point, _, _⟩ := t.during.parts found
  rw [stack] at shape
  have allowed := host_allowed d w stack ⟨shape, act, point⟩ t.during.body t.during.live.1 ctl q hq
  constructor
  · intro same
    obtain ⟨c, hc, over⟩ := allowed (by rw [same]; exact fixed.old)
    exact fixed.free c hc ((ov_covers_iff.mp over).1.symm.trans same)
  intro z named
  obtain ⟨h⟩ := HostPlaces.host_call d ctl
  by_cases inside : z.root.isFrozen = true
  · exact protect_frozen (FrozenSteps.named_unfrozen h (List.mem_cons_of_mem _ mem)) inside
  have nf : z.root.isFrozen = false := Bool.eq_false_iff.mpr inside
  by_cases root : q.root = z.root
  case neg => exact EntriesTyped.protect_apart root
  have kept := t.row_kept d fixed strand stack named nf
  have out : Outside d q.root := by
    rw [root]
    exact kept.1
  obtain ⟨old, _⟩ := fixed.roots z named nf
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ hostWriteTargets d.R.tc h.cb h.hs, y.1 = q := by
    rw [h.written] at mem
    exact List.mem_map.mp mem
  have order := WaitingWrites.order_of reach d.running.2.1 d.running.2.2.1
  rw [stack] at order
  -- The place is under one the row's entries select, as its root is outside the frame.
  have source : ∀ {row : List RowEntry}, d.toRowRun.WrittenFrom row (Opened d.R d.f) y.1 →
      WriteSource.OriginIn d.toRowRun row y.1 := by
    rintro row (⟨e, he, cat, x, hx, cover⟩ | ⟨x, own⟩ | ⟨o, state, opened, _⟩)
    · rw [KeySetCalls.entries_same d] at hx
      exact .entry e he cat x hx cover
    · exact .own x own
    · rw [← root, state] at old
      obtain ⟨_, x, hx, other⟩ : o ∈ w.held ∧ ∃ x ∈ w.below, Opened d.R x := old
      exact ((List.pairwise_cons.mp order.opened).1 x ((front_order shape order.acts).1 x hx) opened other).elim
  obtain ⟨from', parts⟩ := h.writes_from hy
  have origin := source from'.1
  have fixed' : ∀ c, y.1.root ≠ .constant c := WaitingWrites.entry_not_constant d stack
    (SharesKept.agrees_top d.history.agree d.running stack d.point d.body d.state).2 _ (out.entry origin)
  obtain ⟨t', _, type, _, _, address⟩ := h.address hy
  have types : d.R.rootTy d.st.frames d.store = startTy d.toRowContext.toInput :=
    RowShares.boundary_types d.toRowContext.toInput (callBeginsNothing (d := d) h.last h.callee) d.finalBoundary
  rw [types] at address
  exact address_protected (WaitingKept.respects d) (WaitingKept.chain d) kept origin fixed' address
    fun prim => source (parts t' type prim).1

/-! ## A step of the call -/

/-- What an access of an event may do to the places the reference names: it is
not in the binding, it replaces no proper ancestor of one of them, and it covers
none whose value it takes away. -/
def Leaves (r₀ : Root) (v : Held) (a : Access) : Prop :=
  a.place.root ≠ r₀ ∧ ∀ z, Names v z → Protected a.place z ∧
    (a.kind = .consume → a.updateTarget = false → a.place.covers z = false)

omit [Code C P] [DecidableEq Ty] in
theorem Fixed.support (fixed : Fixed w r₀ v ts) {q : Place} (hq : q ∈ ts ++ v.support.places) :
    q.root.isFrozen = true ∨ w.Old q.root := by
  by_cases inside : q.root.isFrozen = true
  · exact .inl inside
  have nf : q.root.isFrozen = false := Bool.eq_false_iff.mpr inside
  rcases List.mem_append.mp hq with hq | hq
  · exact .inr (fixed.roots q (.inl (by rw [fixed.targets]; exact hq)) nf).1
  · exact .inr (fixed.roots _ (.inr ⟨q, hq, rfl⟩) nf).1

omit [DecidableEq Ty] in
/-- An event that spares the old roots and the frozen values handles name, and
whose access leaves the places the reference names, does not end the
reference. -/
private theorem passes_of (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m)
    (caller : Anchors.LentIn R.lent m.store) {e : Event} (spares : w.Spares e)
    (calm : EvApart (Handled m.store) e)
    (leaves : ∀ a, e.kind = .access a → a.kind ≠ .read → Leaves r₀ v a) : CallWrites.PreservesRef r₀ ts v.support e := by
  have target : ∀ {q : Place}, q ∈ ts → Names v q := fun hq => .inl (by rw [fixed.targets]; exact hq)
  have handled : ∀ {q : Place}, q ∈ ts ++ v.support.places → q.root.isFrozen = true → Handled m.store q.root :=
    fun {q} hq inside => (List.mem_append.mp hq).elim (fun hq => t.handled caller (target hq) inside)
      fun hq => t.handled caller (z := q.below [Layout.slots]) (.inr ⟨q, hq, rfl⟩) inside
  constructor
  · intro q us b kind same
    exact spares.binds q us b kind (by rw [same]; exact .inl fixed.old)
  · intro rs kind x hx
    exact ⟨fun same => spares.ends rs kind x hx (by rw [same]; exact .inl fixed.old), fun q hq same =>
      (fixed.support hq).elim (fun inside => calm.2.2.1 rs kind x hx (by rw [← same]; exact handled hq inside))
        fun old => spares.ends rs kind x hx (.inl (by rw [← same]; exact old))⟩
  · intro o kind q hq same
    rcases fixed.support hq with inside | old
    · rw [same] at inside
      cases inside
    · exact spares.completes o kind (.inl (by rw [← same]; exact old))
  · intro b kind
    exact Bool.eq_false_iff.mpr fun has =>
      spares.windows b kind r₀ (List.contains_iff_mem.mp has) (.inl fixed.old)
  · intro a kind ne
    obtain ⟨_, all⟩ := leaves a kind ne
    refine ⟨fun q hq => Bool.eq_false_iff.mpr fun hit => ?_, fun q hq => ?_⟩
    · simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at hit
      exact (all q (target hq)).1 a.place (ov_covers_iff.mpr ⟨hit.1.1.symm, hit.2⟩) hit.1.2 (ov_covers_refl _)
    · exact not_covers (all _ (.inr ⟨q, hq, rfl⟩)).1 (ov_covers_below q _) below_lt
  · intro a kind take mark q hq
    exact ((leaves a kind (by rw [take]; decide)).2 q (target hq)).2 take mark

/-- The places a host call names stay off the reference at the row that makes it. -/
theorem Tracked.made_host (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) (reach : R.Reached m)
    (live : m.ended = none) (history : R.AgreedRun m) (calm : R.Calm m) (found : m.strand? w.call.strand = some st)
    (pending : st.pending = []) (mode : st.mode = .run) (stack : st.frames = f :: callers) {name : String}
    {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    (res : R.result m st f = .ok store evs (.host name args waits dest writes next)) {q : Place}
    (hq : q ∈ dest :: writes) : q.root ≠ r₀ ∧ ∀ z, Names v z → Protected q z := by
  have run : R.Running m w.call.strand st f :=
    ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, calm⟩, live, found, pending, mode, callers, stack⟩
  obtain ⟨fn, j, b, node, i, out, here⟩ := SharesKept.at_of_outside reach run res
  exact t.row_host (SharesKept.contextOf reach history run stack res here) fixed rfl stack rfl hq

/-- An event of a step of the call leaves the places the reference names: it
touches no old root, or a frame of the call made it by its row or its return, or
it writes a place a host call of the call names. -/
theorem Tracked.event_leaves (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) (reach : R.Reached m)
    (live : m.ended = none) (history : R.AgreedRun m) {e : Event} (leaves : w.Leaves m m' e)
    (calm : EvApart (Handled m.store) e) {a : Access} (kind : e.kind = .access a) (ne : a.kind ≠ .read) : Leaves r₀ v a := by
  have other : ∀ {z : Place}, a.place.root ≠ z.root → Protected a.place z ∧
      (a.kind = .consume → a.updateTarget = false → a.place.covers z = false) := fun ne =>
    ⟨EntriesTyped.protect_apart ne, fun _ _ =>
      Bool.eq_false_iff.mpr fun cover => ne (ov_covers_iff.mp cover).1.symm⟩
  have frozen : ∀ z, Names v z → z.root.isFrozen = true → a.place.root ≠ z.root := fun z named inside same =>
    calm.2.1 a kind ne (by rw [same]; exact t.handled (lentKept reach history).lentIn named inside)
  have elsewhere : ¬ w.Old a.place.root → Leaves r₀ v a := by
    intro off
    refine ⟨fun same => off (by rw [same]; exact fixed.old), fun z named => other ?_⟩
    by_cases inside : z.root.isFrozen = true
    · exact frozen z named inside
    · exact fun same => off (by rw [same]; exact (fixed.roots z named (Bool.eq_false_iff.mpr inside)).1)
  have binding : a.place.root ≠ r₀ := by
    intro same
    obtain ⟨c, hc, over, _⟩ := leaves.spares.changes a kind ne (by rw [same]; exact fixed.old)
    exact fixed.free c hc ((ov_covers_iff.mp over).1.symm.trans same)
  rcases leaves.source with apart | ⟨st, f, callers, store, evs, ctl, ev, calm, found, pending, mode, stack, res, mem, made⟩ |
    ⟨st, k, above, g, d, found, stack, hd, made⟩ | ⟨q, ⟨st, found, making | waiting⟩, made⟩
  · exact elsewhere fun old => apart.2.1 a kind ne (.inl old)
  · have mem : a ∈ RowEvent.accesses evs := by
      rw [kind] at made
      cases ev with
      | access x u =>
        cases made
        exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
      | refBind => cases made
    have run : R.Running m w.call.strand st f :=
      ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, calm⟩, live, found, pending, mode, callers, stack⟩
    obtain ⟨fn, j, b, node, i, out, here⟩ := SharesKept.at_of reach run res
    let d : RowDone C P Ty := SharesKept.contextOf reach history run stack res here
    obtain ⟨x, access⟩ := SelectionKept.access_of d.toRowRun mem
    refine ⟨binding, fun z named => ?_⟩
    by_cases inside : z.root.isFrozen = true
    · exact other (frozen z named inside)
    have keeps := access_keeps (WaitingKept.respects d) x (by rw [access]; exact ne)
      (t.row_kept d fixed rfl stack named (Bool.eq_false_iff.mpr inside))
    rw [access] at keeps
    exact keeps
  · rw [kind] at made
    cases made
    exact ⟨binding, fun z named => ⟨(t.saved st found (k :: above ++ [g]) (by rw [stack]; simp) k (by simp) d hd).2 z
      named, fun no => by cases no⟩⟩
  · obtain ⟨f, callers, store, evs, name, args, waits, d, ws, next, calm, pending, mode, stack, res, hq⟩ := making
    rw [kind] at made
    cases made
    exact ⟨binding, fun z named =>
      ⟨(t.made_host fixed reach live history calm found pending mode stack res hq).2 z named, fun no => by cases no⟩⟩
  · obtain ⟨k, d, ws, p, u, mode, hq, _⟩ := waiting
    rw [kind] at made
    cases made
    exact ⟨binding, fun z named => ⟨(t.hosts st found k d ws p u mode q hq).2 z named, fun no => by cases no⟩⟩

/-- The places frames of the call save stay off the reference: a step saves a new
one only where the running row makes a call. -/
theorem Tracked.saved_step (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) (h : R.StepFrom m s st m') :
    ∀ y, m'.strand? w.call.strand = some y → ∀ up, y.frames = up ++ w.below → ∀ k ∈ up, ∀ d ∈ k.dests,
      d.root ≠ r₀ ∧ ∀ z, Names v z → Protected d z := by
  intro y there up shape k hk d hd
  by_cases same : w.call.strand = s
  case neg =>
    obtain ⟨x, _, _, found, _⟩ := t.during.stack
    obtain rfl := Option.some.inj ((other_record h same found).symm.trans there)
    exact t.saved _ found up shape k hk d hd
  subst same
  have found := h.2.2.1
  obtain ⟨X, now, move⟩ := own_move h
  obtain rfl := Option.some.inj (now.symm.trans there)
  cases move with
  | same frames _ => exact t.saved _ found up (frames.symm.trans shape) k hk d hd
  | @top f f' cs before frames _ dests _ =>
    rw [frames] at shape
    cases up with
    | nil => cases hk
    | cons u up =>
      obtain ⟨rfl, rest⟩ := List.cons.inj shape
      have whole : st.frames = f :: up ++ w.below := by simp [before, rest]
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [dests] at hd
        exact t.saved _ found _ whole f (by simp) d hd
      · exact t.saved _ found _ whole k (by simp [hk]) d hd
  | @push f f' z cs store evs entry resume args ds pending mode before res frames saved _ dests _ =>
    rw [frames] at shape
    cases up with
    | nil => cases hk
    | cons u up =>
      obtain ⟨rfl, rest⟩ := List.cons.inj shape
      rcases List.mem_cons.mp hk with rfl | hk
      · have run := SharesKept.running_of h pending mode before
        obtain ⟨fn, j, b, node, i, out, here⟩ := SharesKept.at_of h.1 run res
        rw [saved] at hd
        exact t.row_dest (SharesKept.contextOf h.1 h.2.2.2.2.2.1 run before res here) fixed rfl before hd
      · cases up with
        | nil => cases hk
        | cons u up =>
          obtain ⟨rfl, last⟩ := List.cons.inj rest
          have whole : st.frames = f :: up ++ w.below := by simp [before, last]
          rcases List.mem_cons.mp hk with rfl | hk
          · rw [dests] at hd
            exact t.saved _ found _ whole f (by simp) d hd
          · exact t.saved _ found _ whole k (by simp [hk]) d hd
  | @pop f cs _ _ _ _ _ _ before frames _ =>
    have whole : st.frames = f :: up ++ w.below := by simp [before, ← frames, shape]
    exact t.saved _ found _ whole k (by simp [hk]) d hd

/-- The places of a host call the call's strand waits on after its own step stay
off the reference: it made the call in that step. -/
theorem Tracked.hosts_step (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) (h : R.StepFrom m s st m') :
    ∀ y, m'.strand? w.call.strand = some y → ∀ k d ws p u, y.mode = .host k d ws p u → ∀ q ∈ d :: ws,
      q.root ≠ r₀ ∧ ∀ z, Names v z → Protected q z := by
  intro y there k d ws p u mode
  by_cases same : w.call.strand = s
  case neg =>
    obtain ⟨x, _, _, found, _⟩ := t.during.stack
    obtain rfl := Option.some.inj ((other_record h same found).symm.trans there)
    exact t.hosts _ found k d ws p u mode
  subst same
  have reach := h.1
  have mem : y ∈ m'.strands := List.mem_of_find?_eq_some there
  rcases HostCalls.step_waits reach.1 reach.2.2.1 h.2.2.2.1
      (fun _ hy waits => HostCalls.idle reach.1 reach.2.2.1 hy waits) mem ⟨_, _, _, _, _, mode⟩ with
    ⟨_, ne⟩ | ⟨x, f, callers, store, evs, name, args, dest, writes, next, made, rfl⟩
  · exact (ne (ExitOthers.strand_id there)).elim
  · cases (show (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) = .host k d ws p u from mode)
    have run := made.running
    have res : R.result m x f = .ok store evs (.host name args true d ws p) := made.row
    exact fun q hq => t.made_host fixed reach (SharesKept.live_of h) h.2.2.2.2.2.1 run.1.2.2 run.2.2.1 run.2.2.2.1 run.2.2.2.2.1
      made.frames res hq

/-- A step that keeps the call under way, and whose events leave the places the
reference names, leaves the reference as it was. -/
theorem Tracked.after (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) (reach : R.Reached m)
    (live : m.ended = none) (history : R.AgreedRun m) (k : Nat) (le : w.call.act.2 ≤ k)
    (next : (w.atNumber k le).At m') {new : List Event}
    (grows : m'.trace = m.trace ++ new.toArray) (all : ∀ e ∈ new, w.Leaves m m' e)
    (calm : ∀ e ∈ new, EvApart (Handled m.store) e) (handles : HandlesKept m.store m'.store) (rel : FrameStep.Rel s m m')
    (moves : ∀ r, w.Old r → Standing r m.store →
      Standing r m'.store ∧ Edits (WritesUnder.Under w.chosen) r m.store m'.store)
    (within : CallScope.Within S (w.body.structuralRow R.tc) (w.atNumber k le).call.act m'.store)
    (saved : ∀ y, m'.strand? w.call.strand = some y → ∀ up, y.frames = up ++ w.below → ∀ k ∈ up, ∀ d ∈ k.dests,
      d.root ≠ r₀ ∧ ∀ z, Names v z → Protected d z)
    (hosts : ∀ y, m'.strand? w.call.strand = some y → ∀ k d ws p u, y.mode = .host k d ws p u → ∀ q ∈ d :: ws,
      q.root ≠ r₀ ∧ ∀ z, Names v z → Protected q z) : Tracked (w.atNumber k le) S r₀ v m' := by
  have leaves : ∀ e ∈ new, ∀ a, e.kind = .access a → a.kind ≠ .read → Leaves r₀ v a := fun e he a kind ne =>
    t.event_leaves fixed reach live history (all e he) (calm e he) kind ne
  have events : stepEvents m m' = new := stepEvents_append (by rw [grows]; simp)
  -- A root the call selects no place in is as it was.
  have still : ∀ {r : Root}, w.Old r → (∀ c, w.chosen c → c.root ≠ r) → Standing r m.store →
      m'.store.root? r = m.store.root? r := fun old off there =>
    edits_none (moves _ old there).2 fun p _ ⟨c, hc, over⟩ same =>
      off c hc ((ov_covers_iff.mp over).1.symm.trans same)
  have standing : ∀ k ∈ w.below, ∀ x, Standing (.binding k.act x) m.store := by
    intro k hk x act name eq
    obtain ⟨rfl, _⟩ := Root.binding.inj eq
    obtain ⟨y, above, g, found, frames, _⟩ := t.during.stack
    exact reach.2.2.1.frameLive found (by rw [frames]; simp [hk])
  have root : m'.store.root? r₀ = some v := by
    obtain ⟨k, hk, x, eq⟩ := fixed.waiting
    exact (still fixed.old fixed.free (by rw [eq]; exact standing k hk x)).trans t.root
  have types : R.rootTy w.below m'.store = R.rootTy w.below m.store :=
    WaitingKept.rootTy_same fun k hk fk jk bk point body x hx =>
      still (fixed.binders k hk fk jk bk point body x hx).1 (fixed.binders k hk fk jk bk point body x hx).2
        (standing k hk x)
  obtain ⟨i, last⟩ : ∃ i, lastBind m.trace r₀ = some (i, ts, v.support) := by
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach r₀ v ts t.root fixed.targets
    exact ⟨i, last⟩
  have moved : ∀ z, Names v z → z.root.isFrozen = false →
      Edits (fun p _ => Protected p z) z.root m.store m'.store := by
    intro z named nf
    have there := t.standing z named
    have edits := rel.edits z.root fun act name eq =>
      ⟨there act name eq, (moves _ (fixed.roots z named nf).1 there).1 act name eq⟩
    rw [events] at edits
    refine edits.mono ?_
    rintro p u ⟨e, he, a, kind, writes, rfl, _⟩
    exact ((leaves e he a kind fun read => by simp [Access.writes, read] at writes).2 z named).1
  -- A frozen value it names, and one a selector of it lies in, is as it was.
  have frozen : ∀ q ∈ v.selectors, q.root.isFrozen = true → m'.store.get? q = m.store.get? q := by
    intro q hq inside
    obtain ⟨o, p, eq, held⟩ := t.handled (lentKept reach history).lentIn (z := q.below [Layout.slots])
      (.inr ⟨q, List.mem_append_right _ hq, rfl⟩) inside
    have eq : q.root = .frozen o := eq
    exact FrameStep.get?_of_root (by rw [eq]; exact handles p o held)
  have slots : ∀ q ∈ v.selectors, q.root.isFrozen = false →
      Edits (fun p _ => Protected p (q.below [Layout.slots])) q.root m.store m'.store := fun q hq nf =>
    moved (q.below [Layout.slots]) (.inr ⟨q, List.mem_append_right _ hq, rfl⟩) nf
  refine ⟨next, within, root, ?_, ?_, fun z named => ?_, fun z named nf => ?_, saved, hosts⟩
  · rw [grows]
    exact (valid_over new last t.valid fun e he => passes_of fixed t (lentKept reach history).lentIn
      (all e he).spares (calm e he) (leaves e he)).2
  · refine Anchors.live_moved (fun q hq back => ?_) (fun q hq nf o get => ?_) (.of_handles handles) t.live
    · by_cases inside : q.root.isFrozen = true
      · rw [frozen q hq inside]
        exact back
      · exact heads_kept (Q := fun h => selectorBacked h = true) (fun _ _ same old => same.backed_eq.trans old)
          (slots q hq (Bool.eq_false_iff.mpr inside)) back
    · refine heads_kept (Q := fun h => h = some (.owned (.handle o))) (fun _ _ same old => ?_) (slots q hq nf) get
      subst old
      cases same
      rfl
  · by_cases inside : z.root.isFrozen = true
    · intro act name eq
      rw [eq] at inside
      cases inside
    · exact (moves _ (fixed.roots z named (Bool.eq_false_iff.mpr inside)).1 (t.standing z named)).1
  · refine (t.kept z named nf).imp id fun ⟨formed, low⟩ => ⟨?_, low⟩
    change Formed R.tc m'.store (R.rootTy w.below m'.store) z
    rw [types]
    exact formed.edits (moved z named nf) fun _ _ away => away

/-- One list of events is what a trace grew by. -/
private theorem events_eq {t t' : History} {new new' : List Event} (one : t' = t ++ new.toArray)
    (two : t' = t ++ new'.toArray) : new' = new := by
  have eq := congrArg Array.toList (two.symm.trans one)
  simpa using eq

/-- At a transfer the substituted structural entries, separately from
the full row, remain below the original structural selection. -/
theorem Tracked.transfer (t : Tracked w S r₀ v m) (h : R.StepFrom m s st m')
    {k : Nat} (le : w.call.act.2 ≤ k) (transfer : w.Transfer m s st k) :
    CallScope.Within S (w.body.structuralRow R.tc) (w.atNumber k le).call.act m'.store := by
  obtain ⟨rfl, rfl, f, store, evs, entry, args, rel, stack, act, run, row⟩ := transfer
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of h.1 run row
  obtain ⟨above, g, shape, _, i, _, _⟩ := t.during.parts h.2.2.1
  have empty : above = [] := by
    have size := congrArg List.length (stack.symm.trans shape)
    simp only [List.length_cons, List.length_append] at size
    exact List.length_eq_zero_iff.mp (by omega)
  subst above
  have same : f = g := (List.cons.inj (stack.symm.trans shape)).1
  subst g
  obtain ⟨j', point⟩ := i
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (here.point.symm.trans point))
  obtain rfl := Option.some.inj (here.body.symm.trans t.during.body)
  let d := SharesKept.contextOf h.1 h.2.2.2.2.2.1 run stack row here
  have ctl : d.ctl = .tail entry args rel := rfl
  have bind := TailSteps.entry_bindings (d := d) ctl (TailSteps.free (d := d) h stack).2
  obtain ⟨stored, _⟩ := h.tailControl run.2.2.2.1 run.2.2.2.2.1 stack row
  have origin := (h.1.2.2.1.1.1.2.2 m h.1.2.2.1.2 run.1.2.2 run.2.1 _ st run.2.2.1 run.2.2.2.1 run.2.2.2.2.1 f _ stack
    (StackOrder.frameOrigin h.1 (List.mem_of_find?_eq_some h.2.2.1) f (by rw [stack]; exact List.mem_cons_self))
    _ _ _ _ _ row).trans (congrArg Prod.fst act)
  have fresh : (w.call.act.1, (m.counts w.call.act.1).acts) = TailSteps.fresh d := by
    change _ = (f.origin, ((m.afterRow w.call.strand store evs).counts f.origin).acts)
    rw [Machine.afterRow_counts, origin]
  change CallScope.Within S _ (w.call.act.1, (m.counts w.call.act.1).acts) _
  rw [stored, fresh]
  apply TailSteps.structuralWithin (d := d) ctl bind
  change CallScope.Within S (w.body.structuralRow R.tc) f.act m.store
  rw [act]
  exact t.within

/-- A strand step keeps the waiting reference through a replacement,
a nested call or cleanup, with the appropriate structural row. -/
theorem Tracked.step (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) (h : R.StepFrom m s st m')
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → m'.ended = none) : ∃ k le, Tracked (w.atNumber k le) S r₀ v m' := by
  obtain ⟨new, grows, all⟩ := t.during.events h stays goes
  have reach := h.1
  have rel := FrameStep.stepAt_rel (src := .strand s)
    reach.2.2.1.inv h.2.2.2.1
  obtain ⟨new', grows', calm⟩ := FrozenFrames.step_events h
  obtain rfl := events_eq grows grows'
  have moves := fun r (old : w.Old r) (there : Standing r m.store) =>
    And.intro (t.during.move h stays goes old there).1 (t.during.move h stays goes old there).2.1
  have after := fun k le next within => t.after fixed reach (SharesKept.live_of h) h.2.2.2.2.2.1 k le next
    grows all calm (FrozenSteps.handles_by reach h.2.2.2.2.2.1 h.2.2.2.1) rel moves within
    (t.saved_step fixed h) (t.hosts_step fixed h)
  rcases t.during.follow h stays with next | ⟨k, lt, row, next⟩
  · refine ⟨_, Nat.le_refl _, after _ (Nat.le_refl _) next ?_⟩
    obtain ⟨n, e, taken, eq⟩ := ConsumeKeeps.stepBy_commit h.2.2.2.1
    subst eq
    obtain ⟨y, above, g, found, shape, act, _⟩ := next.stack
    exact (CallScope.part_kept (u := n) reach t.within t.during.live.2 taken (fun y hy => .inl (stays y hy))
      ⟨y, List.mem_of_find?_eq_some found, g, by rw [shape]; simp, act⟩).1
  · exact ⟨k, Nat.le_of_lt lt, after _ (Nat.le_of_lt lt) next (t.transfer h _ row)⟩

/-- So does the host's production of an outcome. -/
theorem Tracked.produce (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) (reach : R.Reached m)
    (history : R.AgreedRun m) (step : stepAt R.code R.env m (.host s) = some m') : Tracked w S r₀ v m' := by
  obtain ⟨next, new, grows, all⟩ := t.during.production reach step
  have rel := FrameStep.stepAt_rel (src := .host s)
    reach.2.2.1.inv step
  obtain ⟨x, k, dest, writes, resume, live, found, _, id, _, mode, strands⟩ := HostCalls.produced_strands step
  -- The strand that waits keeps its frames and the places its host call names.
  have before : ∀ y, m'.strand? w.call.strand = some y → ∃ z, m.strand? w.call.strand = some z ∧
      z.frames = y.frames ∧ ∀ k d ws p u, y.mode = .host k d ws p u → ∃ u', z.mode = .host k d ws p u' := by
    intro y there
    obtain ⟨z, _, _, was, _⟩ := t.during.stack
    refine ⟨z, was, ?_⟩
    by_cases same : z.id = x.id
    · obtain rfl : x = z := Option.some.inj (found.symm.trans (by
        rw [← id, ← same, ExitOthers.strand_id was]
        exact was))
      have now : m'.strand? w.call.strand =
          some { x with mode := .host k dest writes resume (some (R.env.inputs.hostOutcome x.origin k)) } := by
        show strandAt m'.strands _ = _
        rw [strands]
        exact strandAt_setL_self was rfl
      obtain rfl := Option.some.inj (now.symm.trans there)
      refine ⟨rfl, fun k' d ws p u eq => ?_⟩
      cases eq
      exact ⟨_, mode⟩
    · have now : m'.strand? w.call.strand = some z := by
        show strandAt m'.strands _ = _
        rw [strands]
        exact strandAt_setL_other was same
      obtain rfl := Option.some.inj (now.symm.trans there)
      exact ⟨rfl, fun k' d ws p u eq => ⟨u, eq⟩⟩
  obtain ⟨new', grows', calm⟩ := FrozenFrames.production_events reach history (ExitHistory.recording reach) step
  obtain rfl := events_eq grows grows'
  refine t.after fixed reach live history _ (Nat.le_refl _) next grows all calm
    (FrozenSteps.handles_production reach history step) rel (fun r old there => ?_) ?_ (fun y there up shape => ?_)
    fun y there k d ws p u eq => ?_
  · obtain ⟨stands, edits, _⟩ := t.during.produce reach step old there
    exact ⟨stands, edits⟩
  · refine (CallScope.hostFixed reach ⟨t.within, t.during.live.2⟩ step fun y there => ?_).1
    obtain ⟨z, was, frames, _⟩ := before y there
    obtain ⟨above, g, shape, _⟩ := t.during.parts was
    refine .inl ?_
    rw [← frames, shape, List.length_append, List.length_cons, t.during.depth]
    omega
  · obtain ⟨z, was, frames, _⟩ := before y there
    exact t.saved z was up (frames.trans shape)
  · obtain ⟨z, was, _, waits⟩ := before y there
    obtain ⟨u', mode⟩ := waits k d ws p u eq
    exact t.hosts z was k d ws p u' mode

/-- So does the call as far as it goes. -/
theorem Tracked.steps (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m)
    (start : R.At m)
    (path : R.PassesAbove w.call.strand w.call.depth m n) (reach : R.Reached n)
    (goes : w.below = [] → n.ended = none) : ∃ k le, Tracked (w.atNumber k le) S r₀ v n := by
  suffices ∀ k le, Tracked (w.atNumber k le) S r₀ v m → ∃ j hj, Tracked (w.atNumber j hj) S r₀ v n from
    this _ (Nat.le_refl _) t
  clear t
  change PathAbove R.Goes w.call.strand w.call.depth m n at path
  induction path with
  | refl => exact fun k le now => ⟨k, le, now⟩
  | step m m' n src step deep rest ih =>
    intro k le t
    have fixed₁ := fixed.atNumber k le
    have here : R.Reached m := reach.earlier start (CallScope.reaches_of_above (.step _ _ _ src step deep rest))
    have next : R.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above rest)
    have edge := next.edge here.2.2.1 step
    have lives : (w.atNumber k le).below = [] → m'.ended = none :=
      fun empty => goes_before next.2.2.1 rest (goes empty)
    have goesStep := step
    cases start.steps step with
    | @shift sid _ sh =>
      have now := (t.during.shift here sh deep).1
      obtain ⟨new, grows, apart⟩ :=
        (OtherStrands.shift_quiet_of start sh (t.during.unchanged here sh)).events
      obtain ⟨events, trace, quiet⟩ :=
        (OtherStrands.shift_quiet_of (Z := Handled m.store) start sh
          (fun _ _ _ ⟨_, _, eq, _⟩ => by cases eq)).events
      obtain rfl := events_eq grows trace
      refine ih (start.tail goesStep) reach goes k le ?_
      refine t.after fixed₁ here sh.live (allAgree_of_agreeing returnAgrees R m here) _ (Nat.le_refl _) now grows
        (fun e he => .of_apart (apart e he).1) (fun e he => (quiet e he).1)
        (.of_all fun _ => sh.root fun _ _ _ e => nomatch e) ((SeqRun.Steps.shift sh).rel start.inv)
        (fun r old there => ?_) ?_ ?_ ?_
      · exact (t.during.moves start (.step _ _ _ _ goesStep deep (.refl _)) next lives old there).imp_right And.left
      · exact (CallScope.shiftFixed start ⟨t.within, t.during.live.2⟩ sh (fun y hy => .inl (deep y hy))).1
      · intro y hy up shape k hk d hd
        replace hy : m'.strand? w.call.strand = some y := hy
        by_cases same : w.call.strand = sid
        · rw [same] at hy
          obtain rfl := Option.some.inj (hy.symm.trans sh.now)
          cases up with
          | nil => cases hk
          | cons u up =>
            obtain ⟨eq, tail⟩ := List.cons.inj shape
            have prev := t.saved sh.st (show m.strand? w.call.strand = _ by rw [same]; exact sh.found) (sh.f :: up) (by rw [sh.frames, tail]; rfl)
            rcases List.mem_cons.mp hk with rfl | hk
            · exact prev sh.f List.mem_cons_self d (by rw [← eq] at hd; exact hd)
            · exact prev k (List.mem_cons_of_mem _ hk) d hd
        · exact t.saved y ((sh.others same).symm.trans hy) up shape k hk d hd
      · intro y hy k d ws p u mode
        replace hy : m'.strand? w.call.strand = some y := hy
        by_cases same : w.call.strand = sid
        · rw [same] at hy
          obtain rfl := Option.some.inj (hy.symm.trans sh.now)
          have eq : sh.st.mode = .host k d ws p u := mode
          rw [sh.mode] at eq
          cases eq
        · exact t.hosts y ((sh.others same).symm.trans hy) k d ws p u mode
    | honest step =>
      cases src with
      | strand s =>
        have byStep : stepBy R.code R.env m s = some m' := step
        obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
        obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
        have run := allAgree_of_agreeing returnAgrees R m here
        obtain ⟨j, hj, after⟩ := t.step fixed₁ ⟨here, run.agree, found, byStep, run.share, run, edge, goesStep⟩ deep lives
        exact ih (start.tail goesStep) reach goes j (Nat.le_trans le hj) after
      | host s =>
        exact ih (start.tail goesStep) reach goes k le
          (t.produce fixed₁ here (allAgree_of_agreeing returnAgrees R m here) step)
      | terminate =>
        obtain ⟨j, hj, now⟩ := t.during.forward here edge goesStep deep
        refine ih (start.tail goesStep) reach goes j (Nat.le_trans le hj) ?_
        obtain ⟨status, _, _, strands, _, _, store, trace⟩ := stepAt_terminate step
        have found : ∀ y, m'.strand? w.call.strand = some y → m.strand? w.call.strand = some y := fun y hy => by
          rw [← hy]
          exact congrArg (Strands.strandAt · w.call.strand) strands.symm
        obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt here r₀ v ts t.root fixed.targets
        have same : j = k := by
          obtain ⟨y, above, g, look, frames, act, _⟩ := now.stack
          obtain ⟨up, f, before, was, _⟩ := t.during.parts (found y look)
          have eq := List.append_inj' (frames.symm.trans before) (by rfl)
          obtain ⟨rfl, _⟩ := List.cons.inj eq.2
          exact congrArg Prod.snd (act.symm.trans was)
        subst j
        refine ⟨now, by rw [store]; exact t.within, by rw [store]; exact t.root, ?_,
          by rw [store]; exact t.live, by rw [store]; exact t.standing,
          by rw [store]; exact t.kept, fun y hy => t.saved y (found y hy),
          fun y hy => t.hosts y (found y hy)⟩
        have push : m'.trace = m.trace ++ [(⟨[], .hostTermination status, [], true⟩ : Event)].toArray :=
          trace (ExitHistory.recording here)
        rw [push]
        refine (valid_over _ last t.valid fun e he => ?_).2
        rw [List.mem_singleton.mp he]
        constructor <;> intros <;> contradiction

/-! ## The callee's return -/

/-- The end of a scope ends no reference that names nothing in it. -/
private theorem passes_end {e : Event} {roots : List Root} {base : RefSupport} (kind : e.kind = .scopeEnd roots)
    (off : ∀ x ∈ roots, x ≠ r₀ ∧ ∀ q ∈ ts ++ base.places, q.root ≠ x) : CallWrites.PreservesRef r₀ ts base e where
  binds _ _ _ no := by rw [kind] at no; cases no
  ends rs is := by
    rw [kind] at is
    cases is
    exact off
  completes _ no := by rw [kind] at no; cases no
  windows _ no := by rw [kind] at no; cases no
  written _ no := by rw [kind] at no; cases no
  taken _ no := by rw [kind] at no; cases no

omit [Code C P] [DecidableEq Ty] in
/-- A write strictly above no place the reference names does not end it. -/
private theorem passes_write (fixed : Fixed w r₀ v ts) {e : Event} {q : Place}
    (kind : e.kind = .access ⟨.write, q, false, false, []⟩) (all : ∀ z, Names v z → Protected q z) :
    CallWrites.PreservesRef r₀ ts v.support e where
  binds _ _ _ no := by rw [kind] at no; cases no
  ends _ no := by rw [kind] at no; cases no
  completes _ no := by rw [kind] at no; cases no
  windows _ no := by rw [kind] at no; cases no
  written a is _ := by
    rw [kind] at is
    cases is
    refine ⟨fun p hp => Bool.eq_false_iff.mpr fun hit => ?_, fun p hp =>
      not_covers (all _ (.inr ⟨p, hp, rfl⟩)) (ov_covers_below p _) below_lt⟩
    simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at hit
    exact all p (.inl (by rw [fixed.targets]; exact hp)) q (ov_covers_iff.mpr ⟨hit.1.1.symm, hit.2⟩) hit.1.2
      (ov_covers_refl _)
  taken a is take := by
    rw [kind] at is
    cases is
    cases take

/-- **A call keeps its caller's reference.** The step at which the callee returns
leaves the reference in its binding, and valid. -/
theorem Tracked.returned (fixed : Fixed w r₀ v ts) (t : Tracked w S r₀ v m) {g h₀ : Frame P} {fs : List (Frame P)}
    {results : List Owned} (h : R.StepFrom m w.call.strand st m') (pending : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = g :: h₀ :: fs) (below : w.below = h₀ :: fs)
    (res : R.result m st g = .ok store evs (.ret results)) :
    m'.store.root? r₀ = some v ∧ refValid m'.trace r₀ = true := by
  have reach := h.1
  have found := h.2.2.1
  have run := SharesKept.running_of h pending mode stack
  have shape : st.frames = [g] ++ w.below := by rw [stack, below]; rfl
  obtain ⟨above, g', parts, act, _⟩ := t.during.parts found
  obtain ⟨rfl, rfl⟩ : above = [] ∧ g = g' := by
    have both : [g] ++ w.below = (above ++ [g']) ++ w.below := by rw [← shape, parts]; simp
    have front := List.append_cancel_right both
    cases above with
    | nil => exact ⟨rfl, (List.cons.inj front).1⟩
    | cons x xs =>
      have size := congrArg List.length front
      simp at size
  have away : ∀ x, ¬ w.Old (.binding g.act x) := fun x => Ongoing.young (by rw [act]; exact Nat.le_refl _)
  have apart : ∀ x, r₀ ≠ .binding g.act x := fun x same => away x (by rw [← same]; exact fixed.old)
  -- The row leaves the binding.
  have rowRoot : store.root? r₀ = some v :=
    (edits_none (t.during.last reach h.2.2.2.2.2.1 run res rfl act fixed.old).1 fun p _ ⟨c, hc, over⟩ same =>
      fixed.free c hc ((ov_covers_iff.mp over).1.symm.trans same)).trans t.root
  have dropped : (store.dropActivation g.act).root? r₀ = some v :=
    (FrameStep.root?_drop_other store g.act apart).trans rowRoot
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach r₀ v ts t.root fixed.targets
  -- The row's events and the end of the callee's bindings leave it valid.
  have recording := ExitHistory.recording reach
  obtain ⟨first, grows, rows⟩ := ExitSeparate.afterRow_new m st.id store evs recording
  have record : (m.afterRow st.id store evs).record = true := (Machine.afterRow_record _ _ _ _).trans recording
  have ended := congrArg Machine.trace
    (FrameStep.emit_eq (m.afterRow st.id store evs) st.id (activationEnd (m.afterRow st.id store evs) g.act) record)
  obtain ⟨first', grows', calm⟩ := (FrozenFrames.row_events h run stack res).1.events
  obtain rfl := events_eq grows grows'
  have firsts : ∀ e ∈ first', CallWrites.PreservesRef r₀ ts v.support e := by
    intro e he
    obtain ⟨ev, mem, kind⟩ := rows e he
    have spares := t.during.row reach h.2.2.2.2.2.1 run res mem kind
    have leaves : w.Leaves m m e := by
      refine ⟨spares, .inr (.inl ⟨st, g, h₀ :: fs, store, evs, _, ev, run.1.2.2, found, pending, mode, stack, res, mem, kind⟩),
        fun a is take mark old => ?_⟩
      obtain ⟨_, _, _, _, _, _, here⟩ := SharesKept.at_of reach run res
      have acts := here.acts
      simp only [stepActs, Bool.and_eq_true] at acts
      have mem : a ∈ RowEvent.accesses evs := by
        rw [kind] at is
        cases ev with
        | access y u =>
          cases is
          exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
        | refBind => cases is
      have dest := Dests.marked_dest acts.1.2 a mem mark
      cases dest
    exact passes_of fixed t (lentKept reach h.2.2.2.2.2.1).lentIn spares (calm e he).1 fun a is ne =>
      t.event_leaves fixed reach (SharesKept.live_of h) h.2.2.2.2.2.1 leaves (calm e he).1 is ne
  have ends : ∀ e ∈ FrameStep.emitted (m.afterRow st.id store evs) st.id
      (activationEnd (m.afterRow st.id store evs) g.act), CallWrites.PreservesRef r₀ ts v.support e := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    obtain ⟨roots, rfl, own⟩ := OwedRetire.activationEnd_own hk
    refine passes_end rfl fun r hr => ?_
    obtain ⟨x, rfl⟩ := own r hr
    exact ⟨fun same => apart x same.symm, fun q hq same =>
      (fixed.support hq).elim (fun inside => by rw [same] at inside; cases inside)
        fun old => away x (by rw [← same]; exact old)⟩
  have after : lastBind ((m.afterRow st.id store evs).emit st.id
        (activationEnd (m.afterRow st.id store evs) g.act)).trace r₀ = some (i, ts, v.support) ∧
      refValid ((m.afterRow st.id store evs).emit st.id
        (activationEnd (m.afterRow st.id store evs) g.act)).trace r₀ = true := by
    obtain ⟨bound, valid⟩ := valid_over first' last t.valid firsts
    rw [← grows] at bound valid
    rw [ended]
    exact valid_over _ bound valid ends
  -- Each result goes to a place the callee's frame saved.
  obtain ⟨_, _, _, wrote, stored, trace⟩ := ReturnStep.returned h pending mode stack res
  have saved := t.saved st found [g] shape g List.mem_cons_self
  have places : ∀ z ∈ g.dests.zip (results.map Held.owned), z.1 ∈ g.dests ∧ ∃ u, z.2 = .owned u := by
    rintro ⟨p, v⟩ hz
    obtain ⟨hp, hv⟩ := List.of_mem_zip hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨hp, u, rfl⟩
  rw [stored, trace]
  constructor
  · have kept := StoreSame.writePairs_same (r := r₀) _ _ _ wrote fun z hz =>
      StoreSame.Spares.other (saved _ (places z hz).1).1
    unfold RootKept.Same at kept
    rw [kept, Machine.dropActivation_store, Machine.emit_store, Machine.afterRow_store]
    exact dropped
  · let row := m.afterRow st.id store evs
    have recorded : ((row.emit st.id (activationEnd row g.act)).dropActivation g.act).record = true :=
      (Machine.emit_record row st.id (activationEnd row g.act)).trans record
    obtain ⟨new, grows, writes⟩ := OtherStrands.Quiet.written_places recorded wrote (fun z hz => (places z hz).2)
    rw [grows]
    refine (valid_over new after.1 after.2 fun e he => ?_).2
    obtain ⟨z, hz, kind⟩ := writes e he
    exact passes_write fixed kind (saved _ (places z hz).1).2

end CallKeeps
end Kernel
