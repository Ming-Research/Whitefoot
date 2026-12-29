import Whitefoot.OwnProofs.CallEntry
import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.ExitActs
import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.FrameKept
import Whitefoot.OwnProofs.RowDests
import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.RowFits
import Whitefoot.OwnProofs.SharedHolders
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.TargetIdentities
import Whitefoot.OwnProofs.WaitingWrites
import Whitefoot.OwnProofs.WrittenUnfrozen

/-!
# A frame that waits, after a row of the frame running above it

The row of an ordinary node reaches the store it leaves by a chain of edits
(`RowEdits.final_chain`). `limits` names the places every such chain keeps: a
place in no root of the running activation that no `writes` entry of the row
replaces a proper ancestor of. What a waiting frame names is such a place, by
the condition the frame waits under (`WaitingWrites.Waits`), read at each
place an entry of the row covers (`WaitingWrites.Apart`). So the frame agrees
with its state after the row, but at the places the row's control writes
later (`Here.agrees`), and those places stay ready for their results
(`Here.pending`).

A binding of the frame that is not live holds what it held (`Here.same`):
the entry copies and every reference variable are such bindings.

`protectHeld` says that no place a structural entry of the frame above selects
is a proper ancestor of what a valid reference selects or covers a key set it
depends on (`Here.protects`). It
is asked of structural entries only, since a write at a primitive type has no
place below it and is at no key set. A key set the frame's own arguments were
passed with is kept by the condition its call began under (`entryKeysApart`,
`Here.key_kept`) [EFF-5, PRE-1]. No valid reference selects a place inside one
the row's control writes later (`Here.selects_no_dest`): where such a place has
a primitive type, this follows from the values the store holds
(`RowEdits.dest_above`).
-/

namespace Kernel
namespace WaitingKept

open StoreEdits RowEdits WaitingWrites RowKept RowHeldFit StrandLocal

/-! ## Bindings with machine names -/

section Names
variable {Ty : Type} [DecidableEq Ty] {s t : Store} {b : Body Ty} {act : ActId}

omit [DecidableEq Ty] in
/-- Each place the activation may write is one an entry selects below its
parameter's target. -/
theorem written_entry {q : Place} (hq : q ∈ writeEntryPlaces s b act) :
    ∃ e ∈ b.row, e.cat = .writes ∧ q ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param))) := by
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hq
  by_cases hw : e.cat = .writes
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at hm
    exact ⟨e, he, hw, hm⟩
  · simp [hw] at hm

omit [DecidableEq Ty] in
/-- A value of a primitive type's shape that no hole covers has no release
work. -/
theorem primitive_released {tc : TypeCells Ty} (law : LawfulCells tc) {u : Ty} (prim : tc.primitive u = true)
    {v : Owned} {ps : List Path} (fit : fitsF tc (v.size + 1) u v ps = true) (no : ps.contains [] = false) :
    v.releaseWork = false := by
  have plain := law.primitive_not_handle u prim
  cases v <;> first
    | rfl
    | (simp only [fitsF, no, prim, plain, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and] at fit)

omit [DecidableEq Ty] in
/-- A saved return place the waiting check does not separate is a whole
binding of the frame, of a primitive type. -/
theorem unprotected {tc : TypeCells Ty} {dests : List Place} {q : Place} (hq : q ∈ dests)
    (no : q ∉ protectedDest tc b act dests) :
    ∃ x u, q = Place.binding act x ∧ b.decl? x = some (u, .own) ∧ tc.primitive u = true := by
  simp only [protectedDest, List.mem_filter, hq, true_and] at no
  obtain ⟨root, path⟩ := q
  cases root with
  | binding a x =>
    cases path with
    | cons i l => simp at no
    | nil =>
      cases decl : b.decl? x with
      | none => simp [decl] at no
      | some pr =>
        obtain ⟨u, mode⟩ := pr
        cases mode with
        | ref => simp [decl] at no
        | own =>
          simp only [decl, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at no
          obtain ⟨rfl, prim⟩ := no
          exact ⟨x, u, rfl, decl, prim⟩
  | _ => simp at no

/-- The waiting check of a frame carries over to a store in which its own
bindings that hold references are the same and the frame above may write less. -/
theorem waits_same {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool} {tc : TypeCells Ty} {fn r fa : Nat}
    {upper : ActId} {dests : List Place} {ba : Body Ty} {a : AState Ty} (body : prog[fn]? = some b)
    (above : prog[fa]? = some ba) (state : (analyzeBody tc (pr fn) b).pass.ins[r]? = some (some a))
    (same : SameMachine s t act)
    (holders : ∀ z ∈ a.holders, z.invalid = none → t.root? (.binding act z.name) = s.root? (.binding act z.name))
    (narrow : WritesNarrow (writeEntryPlaces s ba upper) (writeEntryPlaces t ba upper))
    (narrowParts : WritesNarrow (writeEntryPlaces s (ba.structuralRow tc) upper)
      (writeEntryPlaces t (ba.structuralRow tc) upper))
    (old : waitsHeld tc prog pr s fn r act fa upper dests = true) :
    waitsHeld tc prog pr t fn r act fa upper dests = true := by
  have refs : waitingRefs t a act = waitingRefs s a act := by
    unfold waitingRefs
    have all : ∀ (l : List (Holder Ty)), (∀ z ∈ l, z.invalid = none →
        t.root? (.binding act z.name) = s.root? (.binding act z.name)) →
        (l.filterMap fun h => if h.invalid.isSome then none else t.root? (.binding act h.name)) =
          l.filterMap fun h => if h.invalid.isSome then none else s.root? (.binding act h.name) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons z l ih =>
        intro each
        have tail := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
        have head : (if z.invalid.isSome then none else t.root? (.binding act z.name)) =
            if z.invalid.isSome then none else s.root? (.binding act z.name) := by
          cases valid : z.invalid with
          | some _ => rfl
          | none => simpa using each z List.mem_cons_self valid
        simp only [List.filterMap_cons, head, tail]
    exact all a.holders holders
  unfold waitsHeld at old ⊢
  simp only [body, above, state, Option.bind_some, id, Bool.and_eq_true] at old ⊢
  obtain ⟨calls, view, viewParts⟩ := old
  refine ⟨calls, ?_⟩
  rw [refs, writes_same (b := b) same, writes_same (b := b.structuralRow tc) same]
  exact ⟨narrow.keeps view, narrowParts.keepsStructural viewParts⟩

end Names

/-! ## The declared types of a stack's roots -/

section Types
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers gs : List (Frame P)}

private theorem find?_mem_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

omit [Code C P] [DecidableEq Ty] in
/-- Frames give the same declared types in two stores where their statement
bindings are the same. -/
theorem rootTy_same {t u : Store} (same : ∀ k ∈ gs, ∀ fk jk bk, R.nodeOf k.point = some (fk, jk) →
    R.prog[fk]? = some bk → ∀ x ∈ bk.atomicBinders, u.root? (.binding k.act x) = t.root? (.binding k.act x)) :
    R.rootTy gs u = R.rootTy gs t := by
  funext r
  cases r with
  | state o =>
    simp only [Realized.rootTy, stackRootTy]
    refine findSome?_congr_mem fun k hk => ?_
    cases hp : R.nodeOf k.point with
    | none => rfl
    | some idx =>
      obtain ⟨fk, jk⟩ := idx
      cases hb : R.prog[fk]? with
      | none => simp only [Option.bind_some, hb, Option.bind_none]
      | some bk =>
        simp only [Option.bind_some, hb]
        congr 1
        refine find?_mem_congr fun x hx => ?_
        simp only [same k hk fk jk bk hp hb x hx]
  | _ => rfl

/-- A row keeps the declared types the frames `gs` of its stack give, where the
running frame is not one of them or its node begins no statement. -/
theorem types_kept {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty} {node : Node Ty}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (sub : ∀ k ∈ gs, k ∈ st.frames)
    (quiet : ∀ k ∈ gs, k.act = f.act → ∀ y p q, Ev.atomicBegin y p q ∉ node.evs) :
    R.rootTy gs u = R.rootTy gs m.store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have top : f ∈ st.frames := by
    obtain ⟨_, _, _, _, _, callers, stack⟩ := run
    rw [stack]
    exact List.mem_cons_self
  refine rootTy_same fun k hk fk jk bk hp hb x hx => ?_
  refine BinderSet.row_keeps reach run res point body atNode ?_ (fun _ eq => nomatch eq) ?_ ?_
  · obtain ⟨t, decl⟩ := Guards.binder_ref reach.1.2.2.2.1 hb hx
    intro s'
    simp only [Realized.rootTy, stackRootTy]
    cases hf : st.frames.find? (·.act == k.act) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp hf k (sub k hk))
    | some y =>
      have act : y.act = k.act := by simpa using List.find?_some hf
      have same := (ExitActs.frames_unique reach mem mem (List.mem_of_find?_eq_some hf) (sub k hk) act).2
      simp [same, hp, hb, decl]
  · intro y eq
    obtain ⟨act, name⟩ := Root.binding.inj eq
    have same := (ExitActs.frames_unique reach mem mem (sub k hk) top act).2
    rw [same, point] at hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
    rw [body] at hb
    obtain rfl := Option.some.inj hb
    exact name ▸ hx
  · intro y eq e he begun
    obtain ⟨z, p, q, _, begins, _⟩ := Ev.begin_of_begun begun
    exact quiet k hk (Root.binding.inj eq).1 z p q (begins ▸ he)

/-- A frame still waits as it must after the strand's row, where the row
leaves its entry copies and what its valid references hold as they were. -/
theorem waitsAt_kept {u : Store} {es : List RowEvent} {ctl : Control P} {g above : Frame P}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok u es ctl)
    (same : SameMachine m.store u g.act)
    (holders : ∀ fn r b a, Waits R m g above fn r b a → ∀ z ∈ a.holders, z.invalid = none →
      u.root? (.binding g.act z.name) = m.store.root? (.binding g.act z.name))
    (old : R.WaitsHeldAt m g above) : (R.valuedAt m).WaitsHeldAt (m.afterRow s u es) g above := by
  obtain ⟨fn, r, b, a, w⟩ := waits_of reach old
  obtain ⟨fn', r', fa, ja, point, pointA, held⟩ := old
  rw [w.point] at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
  cases body : R.prog[fa]? with
  | none => simp [waitsHeld, w.body, body] at held
  | some ba =>
    refine ⟨fn, r, fa, ja, w.point, pointA, ?_⟩
    rw [Machine.afterRow_store]
    have whole := row_narrow (R := R) ba above.act reach run res
    have parts := row_narrow (R := R) (ba.structuralRow R.tc) above.act reach run res
    exact waits_same w.body body (Realized.ins_of_stateAt w.body w.state) same (holders fn r b a w) whole parts held

omit [Code C P] [DecidableEq Ty] in
/-- The type a stack gives an object's state is the declared type of a
statement binding that names the object. -/
theorem named_binder (mem : st ∈ m.strands) (sub : ∀ k ∈ gs, k ∈ st.frames) {o : ObjId} {u : Ty}
    (h : R.rootTy gs m.store (.state o) = some u) :
    StatementBindings.BinderNames R m o (some (u, .ref)) := by
  simp only [Realized.rootTy, stackRootTy] at h
  obtain ⟨k, hk, named⟩ := List.exists_of_findSome?_eq_some h
  cases hp : R.nodeOf k.point with
  | none => simp [hp] at named
  | some idx =>
    obtain ⟨fn, j⟩ := idx
    cases hb : R.prog[fn]? with
    | none => simp [hp, hb] at named
    | some b =>
      simp only [hp, hb, Option.bind_some] at named
      obtain ⟨x, found, decl⟩ := Option.bind_eq_some_iff.mp named
      have held := List.find?_some found
      refine ⟨k, b, x, ⟨st, mem, sub k hk, fn, j, hp, hb, List.mem_of_find?_eq_some found⟩,
        ⟨[], beq_iff_eq.mp held⟩, ?_⟩
      split at decl
      · rename_i eq
        cases decl
        exact eq
      · cases decl

/-- A declared type the lower frames of a stack give a root is the one the
whole stack gives it. -/
theorem root_suffix_of_typed {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m)
    (binders : StatementBindings.BindersTyped R m) (mem : st ∈ m.strands) (suf : gs <:+ st.frames) {r : Root} {u : Ty}
    (h : R.rootTy gs m.store r = some u) : R.rootTy st.frames m.store r = some u := by
  obtain ⟨pre, eq⟩ := suf
  cases r with
  | binding a x =>
    simp only [Realized.rootTy, stackRootTy] at h ⊢
    cases hf : gs.find? (·.act == a) with
    | none =>
      simp only [hf] at h
      cases full : st.frames.find? (·.act == a) with
      | none => exact h
      | some y =>
        have act : y.act = a := by simpa using List.find?_some full
        have away := StackOrder.callerTy_none reach mem (List.mem_of_find?_eq_some full) x
        rw [act, h] at away
        cases away
    | some k =>
      have order := StackOrder.activationOrder reach mem
      rw [← eq] at order
      have across := (List.pairwise_append.mp order).2.2
      have act : k.act = a := by simpa using List.find?_some hf
      have above : pre.find? (·.act == a) = none := List.find?_eq_none.mpr fun y hy same => by
        have lt := (across y hy k (List.mem_of_find?_eq_some hf)).2
        have act' : y.act = a := by simpa using same
        rw [act, act'] at lt
        exact Nat.lt_irrefl _ lt
      rw [← eq]
      simp only [List.find?_append, above, hf, Option.none_or]
      simpa only [hf] using h
  | state o =>
    have bound := named_binder mem (fun k hk => by rw [← eq]; exact List.mem_append_right _ hk) h
    cases full : R.rootTy st.frames m.store (.state o) with
    | none =>
      simp only [Realized.rootTy, stackRootTy] at full h
      rw [← eq, List.findSome?_append, h] at full
      simp at full
    | some v =>
      have other := named_binder mem (fun _ hk => hk) full
      cases binders.agree _ _ _ other bound
      rfl
  | constant c => exact h
  | frozen o => simp [Realized.rootTy, stackRootTy] at h
  | word o => simp [Realized.rootTy, stackRootTy] at h

theorem root_suffix (reach : R.Reached m) (mem : st ∈ m.strands) (suf : gs <:+ st.frames) {r : Root} {u : Ty}
    (h : R.rootTy gs m.store r = some u) : R.rootTy st.frames m.store r = some u :=
  root_suffix_of_typed reach (StatementBindings.bindersTyped_reached reach) mem suf h

/-- Of a place typed by the lower frames the whole stack gives the same type
of its root. -/
theorem suffix_root (reach : R.Reached m) (mem : st ∈ m.strands) (suf : gs <:+ st.frames) {tc : TypeCells Ty}
    {u : Store} {t : Ty} {q : Place} (typed : typedAt tc u (R.rootTy gs m.store) t q = true) :
    R.rootTy st.frames m.store q.root = R.rootTy gs m.store q.root := by
  by_cases const : ∃ c, q.root = .constant c
  · obtain ⟨c, root⟩ := const
    rw [root]
    rfl
  cases frozen : q.root.isFrozen with
  | true =>
    cases root : q.root with
    | frozen o => rfl
    | _ => rw [root] at frozen; cases frozen
  | false =>
    have nc : ∀ c, q.root ≠ .constant c := fun c root => const ⟨c, root⟩
    obtain ⟨u, root, _⟩ := typed_parts nc (RowEdit.typedAt_some nc frozen typed) typed
    rw [root]
    exact root_suffix reach mem suf root

omit [Code C P] [DecidableEq Ty] in
theorem filled_root {tc : TypeCells Ty} {u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : rt' q.root = rt q.root) : slotFilled tc u rt' q = slotFilled tc u rt q := by
  rcases EntryOccupancy.slot_cases (tc := tc) q with always | ⟨p, j, rfl⟩
  · rw [always, always]
  · exact EntryOccupancy.slotFilled_same (EntryOccupancy.storageAt_root (q := p) h) fun _ _ => rfl

end Types

/-! ## The entry targets of a waiting frame -/

section EntryTargets
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}
  {s : StrandId} {st : Strand P} {f above g : Frame P} {rest : List (Frame P)}

omit [Code C P] [DecidableEq Ty] in
theorem targets_mem {v : Held} {z : Place} (hz : z ∈ v.targets.getD []) : ∃ ts, v.targets = some ts ∧ z ∈ ts := by
  cases ht : v.targets with
  | none => simp [ht] at hz
  | some ts => exact ⟨ts, rfl, by simpa [ht] using hz⟩

omit [Code C P] in
/-- A place under one the frame above may write, or in a root the frames from
`g` down do not name, is in no binding of `g` that is not live. -/
theorem dead_apart {fn r : Nat} {b : Body Ty} {a : AState Ty} (waits : Waits R m g above fn r b a)
    {p : Place} (place : WaitingWrites.Apart R m id above (g :: rest) p) {x : String} (dead : x ∉ a.live) :
    p.root ≠ .binding g.act x := by
  intro root
  rcases place with ⟨w, hw, cover⟩ | off
  · have live := (waits.allows w hw).2.1
    have eq : w.root = .binding g.act x := (ov_covers_iff.mp cover).1.symm.trans root
    simp only [liveHeld, eq, bne_self_eq_false, Bool.false_or] at live
    exact dead (List.contains_iff_mem.mp live)
  · exact off (by rw [root]; exact Foot.own x)

/-- No target a parameter the function's row reaches was passed lies strictly
inside a place of no frozen value that is under one the frame above may write,
or in a root the frames from `g` down do not name. -/
theorem entry_protects {fn r : Nat} {b : Body Ty} {a : AState Ty} (reach : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (suf : (g :: rest) <:+ st.frames) (order : Order R (g :: rest))
    (waits : Waits R m g above fn r b a) {p : Place} (place : WaitingWrites.Apart R m id above (g :: rest) p)
    (nf : p.root.isFrozen = false) (apart : rowsApartHeld m.store b g.act = true) (wf : heldWellFormed m.store g.act = true)
    {x : String} (row : b.inRow x = true) {v : Held}
    (root : m.store.root? (.binding g.act (entryName x)) = some v) {z : Place} (hz : z ∈ v.targets.getD []) :
    Protected p z := by
  obtain ⟨ts, ht, mem⟩ := targets_mem hz
  have foot := entry_foot reach run suf root ht mem
  by_cases same : p.root = z.root
  · rcases place with ⟨w, hw, cover⟩ | off
    · have wroot : w.root = z.root := (ov_covers_iff.mp cover).1.symm.trans same
      have cov := (waits.allows w hw).1
      unfold coverHeld at cov
      rcases Bool.or_eq_true_iff.mp cov with own | covered
      · exfalso
        cases hr : w.root with
        | binding act n =>
          simp only [hr, beq_iff_eq] at own
          subst own
          exact ov_entry_outside (Bool.and_eq_true_iff.mp wf).1 x root z hz n (wroot.symm.trans hr)
        | state o =>
          simp only [hr] at own
          obtain ⟨y, label⟩ := label_of_binder own
          obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt reach _ v ts root ht
          obtain ⟨u, hu, opened⟩ := named_open reach run suf (o := o)
            (.inl ⟨x, k, ts, v.support, last, .inl (.inl ⟨z, mem, wroot.symm.trans hr⟩)⟩)
          exact (List.pairwise_cons.mp order.opened).1 u hu
            ⟨fn, r, b, y, waits.point, waits.body, label⟩ opened
        | constant c => simp [hr] at own
        | frozen o => rw [same, ← wroot, hr] at nf; cases nf
        | word o => rw [← wroot, hr] at foot; exact foot
      · obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp covered
        obtain ⟨e, he, writes, selected⟩ := written_entry hq
        exact EntriesTyped.entry_protected apart wf row root hz he writes selected (ov_covers_trans hc cover) nf
    · exact (off (by rw [same]; exact foot)).elim
  · exact EntriesTyped.protect_apart same

end EntryTargets

/-! ## The edits of the row -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat} {b : Body Ty} {a : AState Ty}
  {L : List Place} {q : Place}

/-- No entry of the row covers a place of a frozen value. -/
theorem entry_unfrozen {p : Place} (h : RowEdits.Entry d p) : p.root.isFrozen = false := by
  obtain ⟨e, mem, writes, w, selected, cover⟩ := h
  rw [(ov_covers_iff.mp cover).1]
  exact d.toRowContext.entry_unfrozen mem writes selected

/-- The widest limits the edits of the row respect. -/
def limits (d : RowDone C P Ty) : Limits where
  kept z := Outside d z.root ∧
    ((∀ p, RowEdits.Entry d p → (∀ c, p.root ≠ .constant c) → Protected p z) ∨
      Shaped d z ∧ ∀ p, RowEdits.Structural d p → (∀ c, p.root ≠ .constant c) → Protected p z)
  apart z := Outside d z.root ∧ ∀ p, RowEdits.Entry d p → (∀ c, p.root ≠ .constant c) → p.overlaps z = false
  under := rowHoles d.m.store d.b d.f.act []

theorem respects (d : RowDone C P Ty) : Respects d (limits d) where
  under _ h := h
  outside _ h := h.elim (·.1) (·.1)
  kept _ h := h.2
  apart _ h := h.2

theorem chain (d : RowDone C P Ty) : Chain (limits d) d.R.tc (startTy d.toRowContext) d.m.store d.store :=
  final_chain (respects d)

/-- A whole root the row's activation does not own is kept: it has no proper
ancestor. -/
theorem whole_kept {x : Root} (outside : Outside d x) : (limits d).kept ⟨x, []⟩ :=
  ⟨outside, .inl fun _ _ _ _ _ lt => absurd lt (Nat.not_lt_zero _)⟩

/-- A place apart from every write of the row is kept. -/
theorem kept_of_apart (h : (limits d).apart q) : (limits d).kept q :=
  ⟨h.1, .inl fun p entry nc _ cover _ hit => by
    have no := h.2 p entry nc
    unfold Place.overlaps at no
    rw [ov_covers_trans hit cover] at no
    cases no⟩

/-- A place a frame above saves for its return, seen from the end of the row:
the row keeps it, it has a typed position, and it holds no value whose
release does work unless it held it before. -/
def Left (d : RowDone C P Ty) (q : Place) : Prop :=
  (limits d).kept q ∧ (∃ t, typedAt d.R.tc d.m.store (startTy d.toRowContext) t q = true) ∧
    ((limits d).apart q ∨ ∀ v, d.store.get? q = some v → v.releaseWork = false)

theorem Left.typed (h : Left d q) : ∃ t, typedAt d.R.tc d.store (startTy d.toRowContext) t q = true := by
  obtain ⟨kept, ⟨t, typed⟩, _⟩ := h
  exact ⟨t, (chain d).typed kept typed⟩

/-- A root has the same declared type when the row ends, where the row begins no
statement on a state. -/
theorem end_types {x : Root} (state : ∀ o, x = .state o → d.node.beginsAtomic = false) :
    d.R.rootTy d.st.frames d.store x = startTy d.toRowContext x := by
  cases root : x with
  | state o => exact congrFun (RowShares.boundary_types d.toRowContext (state o root) d.finalBoundary) _
  | _ => exact RowShares.rootTy_off_state d.R d.st.frames d.m.store d.store (fun _ h => by cases h)

/-! ## A frame that waits below the running one -/

/-- The locations of the state on entry to a node have no referent step in
their known paths or below their targets. -/
theorem state_paths {now : Prop} {R : Realized C P Ty} {m : Machine P} {fn j : Nat} {b : Body Ty} {a : AState Ty}
    {K : Machine P → Prop} (reach : R.ReachedOver now K m) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a) :
    ∀ z ∈ a.holders, ∀ l ∈ z.targets, Joins.Resolved l ∧ l.suffixResolved := by
  obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
  have ins := Realized.ins_of_stateAt body state
  have inside := (TargetIdentities.analysis_input ins).1
  rw [(pass.atNode inside).before] at ins
  have here := (pass.goodAt inside).1
  rw [Option.some.inj (Option.some.inj ins)] at here
  exact fun z mem l hl => ⟨(here.holders.paths z mem l hl).known, (here.holders.paths z mem l hl).suffix⟩

/-- Frame `g`, at node `r` of body `b` in state `a`, waits below the frame
`above`, and each place an entry of the running row covers is under one
`above` may write, or in a root the frames from `g` down do not name, and so
for the structural entries of the two. None of those places is in a named
constant. -/
structure Here (d : RowDone C P Ty) (callers : List (Frame P)) (above g : Frame P) (rest : List (Frame P))
    (fn r : Nat) (b : Body Ty) (a : AState Ty) : Prop where
  stack : d.st.frames = d.f :: callers
  suffix : (above :: g :: rest) <:+ d.st.frames
  waits : Waits d.R d.m g above fn r b a
  apart : ∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id above (g :: rest) p
  structural : ∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (parts d.R) above (g :: rest) p
  writes : ∀ p, RowEdits.Entry d p → ∀ c, p.root ≠ .constant c

/-- A place shorter than a key set's slots that covers them covers the set. -/
private theorem above_slots {x y : Place} (cover : x.covers (y.below [Layout.slots]) = true)
    (lt : x.path.length < (y.below [Layout.slots]).path.length) : x.covers y = true := by
  rcases cover_one cover with over | eq
  · exact over
  · rw [eq] at lt
    exact (Nat.lt_irrefl _ lt).elim

namespace Here

variable (h : Here d callers above g rest fn r b a)
include h

omit h in
theorem strand : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1

theorem suf : (g :: rest) <:+ d.st.frames := (List.suffix_cons above _).trans h.suffix

theorem low : ∀ x ∈ g :: rest, x ∈ callers := by
  intro x hx
  have suffix := h.suffix
  rw [h.stack] at suffix
  rcases List.suffix_cons_iff.mp suffix with eq | suf
  · rw [← (List.cons.inj eq).2]
    exact hx
  · exact suf.subset (List.mem_cons_of_mem _ hx)

theorem order : Order d.R (g :: rest) := by
  have full := order_of d.reached d.running.2.1 d.running.2.2.1
  exact ⟨full.acts.sublist h.suf.sublist, full.opened.sublist h.suf.sublist⟩

/-- A root the frames from `g` down name is none of the running frame's. -/
theorem outside {x : Root} (foot : Foot d.R (g :: rest) x) : Outside d x :=
  foot_outside d h.stack (foot.mono h.low)

theorem live_own {x : String} (live : x ∈ a.live) : ∃ t, b.decl? x = some (t, .own) := by
  have formed := Creation.formed_at d.reached.1.2.1 h.waits.body
    (Realized.ins_of_stateAt h.waits.body h.waits.state) (List.getElem?_eq_getElem h.waits.inside)
  simp only [nodeFormed, Bool.and_eq_true] at formed
  have own : b.isOwn x = true := List.all_eq_true.mp formed.2 x live
  cases decl : b.decl? x with
  | none => simp [Body.isOwn, decl] at own
  | some pr =>
    obtain ⟨t, mode⟩ := pr
    cases mode with
    | ref => simp [Body.isOwn, decl] at own
    | own => exact ⟨t, rfl⟩

theorem machine_dead {x : String} (machine : machineName x = true) : x ∉ a.live := by
  intro live
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  obtain ⟨t, decl⟩ := h.live_own live
  have no := Creation.declared_name names h.waits.body decl
  rw [machine] at no
  cases no

theorem ref_dead {x : String} (ref : ReferenceNames.ReadUnder b x) : x ∉ a.live := by
  rcases ref with ⟨t, decl⟩ | ⟨y, rfl⟩
  · intro live
    obtain ⟨u, own⟩ := h.live_own live
    rw [decl] at own
    cases own
  · exact h.machine_dead (Creation.entry_machine y)

/-- No edit of the row is in a binding of the frame that is not live. -/
theorem still {x : String} (dead : x ∉ a.live) : (limits d).still (.binding g.act x) := by
  exact .inl ⟨h.outside (Foot.own x), fun p entry _ =>
    ov_overlaps_of_root (dead_apart h.waits (h.apart p entry) dead)⟩

theorem same {x : String} (dead : x ∉ a.live) :
    d.store.root? (.binding g.act x) = d.m.store.root? (.binding g.act x) := (chain d).root (h.still dead)

theorem machine : SameMachine d.m.store d.store g.act := fun _ machine => h.same (h.machine_dead machine)

/-- No place a structural entry of the frame above selects is a proper
ancestor of a place a valid reference selects, or covers its range's base or
a key set it depends on. -/
theorem protects {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {v : Held}
    (root : d.m.store.root? (.binding g.act z.name) = some v) {w : Place}
    (hw : Writes d.R d.m (parts d.R) above w) :
    (∀ q ∈ v.targets.getD [], machineRel.properPrefix w q = false) ∧ (∀ o ∈ v.base, w.covers o.toPlace = false) ∧
      ∀ y ∈ v.selectors, w.covers y = false := by
  have all := List.all_eq_true.mp (h.waits.structural w hw).2 v
    (List.mem_filterMap.mpr ⟨z, mem, by simp [valid, root]⟩)
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at all
  refine ⟨all.1.1, fun o base => ?_, fun y hy => ?_⟩
  · have away := all.1.2
    rw [Option.mem_def.mp base] at away
    exact away
  refine Bool.eq_false_iff.mpr fun hit => ?_
  have some_ := List.any_eq_true.mpr ⟨y, hy, hit⟩
  rw [all.2] at some_
  cases some_

/-- The target a parameter the function's row reaches was passed is kept. -/
theorem entry_kept (apart : rowsApartHeld d.m.store b g.act = true) (wf : heldWellFormed d.m.store g.act = true)
    {x : String} (row : b.inRow x = true) {v : Held}
    (root : d.m.store.root? (.binding g.act (entryName x)) = some v) {z : Place} (hz : z ∈ v.targets.getD []) :
    (limits d).kept z := by
  obtain ⟨ts, ht, mem⟩ := targets_mem hz
  exact ⟨h.outside (entry_foot d.reached d.running h.suf root ht mem), .inl fun p entry _ =>
    entry_protects d.reached d.running h.suf h.order h.waits (h.apart p entry) (entry_unfrozen entry) apart wf row root hz⟩

/-- What a valid reference of the frame selects is kept, and so are the slots
of its range's base. -/
theorem holder_kept {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {w : RowSelection Ty}
    (known : w.Known d.R.tc (d.R.val d.m g) g.act d.m.store (startTy d.toRowContext) b z) :
    (∀ q ∈ w.targets, (limits d).kept q) ∧ ∀ q ∈ w.held.base, (limits d).kept (q.below [Layout.slots]) := by
  obtain ⟨root, targets, _, _, qualified, _⟩ := known
  obtain ⟨types, base⟩ := RowEditAccess.targets_typed targets qualified
  have foot : ∀ x, ExitHistory.Selects w.targets w.held.base x → Foot d.R (g :: rest) x := fun x sel =>
    holder_foot d.reached d.running h.suf h.waits.point h.waits.body h.waits.state mem valid root targets (.inl sel)
  constructor
  · intro q hq
    have named := foot q.root (.inl ⟨q, hq, rfl⟩)
    have shape : Shaped d q := by
      rcases types q hq with address | word
      · exact .inl address
      · exact .inr (.inr (.inr word))
    refine ⟨h.outside named, .inr ⟨shape, fun p entry _ x cover lt hit => ?_⟩⟩
    rcases h.structural p entry with ⟨o, ho, top⟩ | off
    · have no := (h.protects mem valid root ho).1 q (by rw [targets]; exact hq)
      have high := ov_covers_trans top hit
      have all := ov_covers_iff.mp (ov_covers_trans high cover)
      rw [RowEditClass.proper_of_prefix all.1.symm
        (Nat.lt_of_le_of_lt (ov_covers_iff.mp high).2.length_le lt) all.2] at no
      cases no
    · exact off (by rw [← (ov_covers_iff.mp (ov_covers_trans hit cover)).1]; exact named)
  · intro q hq
    have named := foot q.root (.inr ⟨q, hq, rfl⟩)
    obtain ⟨t, storage⟩ := base q hq
    refine ⟨h.outside named, .inr ⟨.inr (.inl ⟨q, _, t, rfl, storage⟩), fun p entry _ x cover lt hit => ?_⟩⟩
    have over : x.covers q = true := by
      rcases cover_one cover with over | eq
      · exact over
      · rw [eq] at lt
        exact (Nat.lt_irrefl _ lt).elim
    rcases h.structural p entry with ⟨o, ho, top⟩ | off
    · have no := (h.protects mem valid root ho).2.1 q hq
      rw [ov_covers_trans top (ov_covers_trans hit over)] at no
      cases no
    · exact off (by rw [← (ov_covers_iff.mp (ov_covers_trans hit over)).1]; exact named)

/-- A key set an argument of the frame was passed with is apart from what the
frame may write [PRE-1], and so from each place under one the frame above it
writes. -/
theorem entry_key_apart {y : Place} (entry : EntryKey d.m.store b g.act y) (passed : entryKeysApart d.m.store b g.act)
    (foot : Foot d.R (g :: rest) y.root)
    (place : WaitingWrites.Apart d.R d.m id above (g :: rest) q) : q.covers y = false := by
  obtain ⟨away, clear⟩ := passed y entry
  refine Bool.eq_false_iff.mpr fun top => ?_
  rcases place with ⟨w, hw, over⟩ | off
  · have wy := ov_covers_trans over top
    have wroot : y.root = w.root := (ov_covers_iff.mp wy).1
    have cov := (h.waits.allows w hw).1
    unfold coverHeld at cov
    rcases Bool.or_eq_true_iff.mp cov with own | under
    · cases hr : w.root with
      | binding act n =>
        simp only [hr, beq_iff_eq] at own
        subst own
        simp [outsideAct, wroot, hr] at away
      | state o =>
        simp only [hr] at own
        obtain ⟨n, label⟩ := label_of_binder own
        obtain ⟨x', _, e, saved, he⟩ := entry
        obtain ⟨ts', targets⟩ : ∃ ts', e.targets = some ts' := by
          cases e with
          | owned o => simp [Held.selectors] at he
          | ref | range => exact ⟨_, rfl⟩
        obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt d.reached _ e ts' saved targets
        obtain ⟨u, hu, opened⟩ := named_open d.reached d.running h.suf (o := o)
          (.inl ⟨x'.1, k, ts', e.support, last, .inr ⟨y, he, wroot.trans hr⟩⟩)
        exact (List.pairwise_cons.mp h.order.opened).1 u hu
          ⟨fn, r, b, n, h.waits.point, h.waits.body, label⟩ opened
      | constant c => simp [hr] at own
      | frozen o => simp [hr] at own
      | word o => rw [wroot, hr] at foot; exact foot
    · obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp under
      obtain ⟨e, he, writes, selected⟩ := written_entry hq
      have no := clear e he writes q selected
      rw [ov_covers_trans hc wy] at no
      cases no
  · exact off (by rw [← (ov_covers_iff.mp top).1]; exact foot)

/-- So the row that runs keeps it. -/
theorem entry_key_kept {y : Place} (entry : EntryKey d.m.store b g.act y) (passed : entryKeysApart d.m.store b g.act)
    (foot : Foot d.R (g :: rest) y.root) : (limits d).kept (y.below [Layout.slots]) := by
  refine ⟨h.outside foot, .inl fun p covered _ x cover lt hit => ?_⟩
  have no := h.entry_key_apart entry passed foot (h.apart p covered)
  rw [ov_covers_trans hit (above_slots cover lt)] at no
  cases no

/-- A place of a frozen value is kept: no entry of the row is in one [SHARE-1]. -/
theorem frozen_kept {z : Place} (inside : z.root.isFrozen = true) : (limits d).kept z := by
  have foot : Foot d.R (g :: rest) z.root := by
    cases root : z.root with
    | frozen o => trivial
    | _ => rw [root] at inside; cases inside
  refine ⟨h.outside foot, .inl fun p entry _ x cover _ hit => ?_⟩
  have nf := entry_unfrozen entry
  rw [← (ov_covers_iff.mp (ov_covers_trans hit cover)).1, inside] at nf
  cases nf

/-- Each key set or handle a valid reference of the frame depends on is kept
[PRE-1, SHARE-1]. One its own arguments were passed with is apart from what the
frame may write; one a dependency of the variable selects has such a type, and
no place the frame above writes structurally covers it. -/
theorem key_kept {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {v : Held} {ts : List Place}
    (root : d.m.store.root? (.binding g.act z.name) = some v) (ht : v.targets = some ts) {G : TargetMap}
    (share : frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a) {y : Place}
    (hy : y ∈ v.selectors) : (limits d).kept (y.below [Layout.slots]) := by
  obtain ⟨_, keys, passed⟩ := share
  have foot : Foot d.R (g :: rest) y.root :=
    holder_foot d.reached d.running h.suf h.waits.point h.waits.body h.waits.state mem valid root ht (.inr ⟨y, hy, rfl⟩)
  have out : Outside d (y.below [Layout.slots]).root := h.outside foot
  rcases FrozenBindings.KeysOf.cases (keys z mem valid v root) hy with inside | entry | ⟨dep, _, _, val, _, reads⟩
  · exact h.frozen_kept inside
  · exact h.entry_key_kept entry passed foot
  · obtain ⟨t, typed, key⟩ := RowKeyEdits.reads_typed (KeySets.reads_iff.mp reads)
    refine ⟨out, .inr ⟨.inr (.inr (.inl ⟨y, t, rfl, typed, key⟩)), fun p entry _ x cover lt hit => ?_⟩⟩
    have top := ov_covers_trans hit (above_slots cover lt)
    rcases h.structural p entry with ⟨o, ho, over⟩ | off
    · have no := (h.protects mem valid root ho).2.2 y hy
      rw [ov_covers_trans over top] at no
      cases no
    · exact off (by rw [← (ov_covers_iff.mp top).1]; exact foot)

/-- A binding declared for a value has its declared type on the stack. -/
theorem own_type {x : String} {t : Ty} (decl : b.decl? x = some (t, .own)) :
    startTy d.toRowContext (.binding g.act x) = some t := by
  refine root_suffix d.reached (strand (d := d)) h.suf ?_
  simp [Realized.rootTy, stackRootTy, h.waits.point, h.waits.body, decl]

theorem own_typed {x : String} {t : Ty} (decl : b.decl? x = some (t, .own)) (s : Store) :
    typedAt d.R.tc s (startTy d.toRowContext) t (Place.binding g.act x) = true := by
  simp [typedAt, Place.binding, h.own_type decl, typeUnder, Place.covers]

/-- A binding declared for a value of a primitive type has no typed place
strictly inside it. -/
theorem primitive_whole {x : String} {u t : Ty} (decl : b.decl? x = some (u, .own))
    (prim : d.R.tc.primitive u = true) (root : q.root = .binding g.act x) {s : Store}
    (typed : placeTyped d.R.tc s (startTy d.toRowContext) t q = true) : q = Place.binding g.act x := by
  have nc : ∀ c, q.root ≠ .constant c := fun c eq => by rw [root] at eq; cases eq
  have address : RowEdit.Placed d.R.tc s (startTy d.toRowContext) q :=
    (Bool.or_eq_true_iff.mp typed).imp (fun typed => ⟨t, CallFill.address_of_typed nc
      (RowEdit.typedAt_some nc (by rw [root]; rfl) typed) typed⟩) (wordPos_of_typed nc)
  have whole := CallFill.address_of_typed (fun c eq => by cases eq)
    (by rw [show (Place.binding g.act x).root = .binding g.act x from rfl, h.own_type decl]; rfl) (h.own_typed decl s)
  have no := RowEditAccess.primitive_no_placed prim whole address
  obtain ⟨r, path⟩ := q
  have root : r = .binding g.act x := root
  subst root
  cases path with
  | nil => rfl
  | cons i l =>
    rw [RowEditClass.proper_of_prefix (a := Place.binding g.act x) (q := ⟨.binding g.act x, i :: l⟩) rfl
      (Nat.zero_lt_succ _) List.nil_prefix] at no
    cases no

/-- A place the frame above saves for its return is left ready. -/
theorem dest_left (hq : q ∈ above.dests) (nf : q.root.isFrozen = false) {t : Ty}
    (typed : typedAt d.R.tc d.m.store (d.R.rootTy (g :: rest) d.m.store) t q = true) : Left d q := by
  have foot := dest_foot d.reached d.running h.suffix hq nf typed
  have out := h.outside foot
  have typed' : typedAt d.R.tc d.m.store (startTy d.toRowContext) t q = true := by
    rw [EntriesTyped.typedAt_root (suffix_root d.reached (strand (d := d)) h.suf typed)]
    exact typed
  by_cases prot : q ∈ protectedDest d.R.tc b g.act above.dests
  · have apart : (limits d).apart q := ⟨out, fun p entry _ => by
      rcases h.apart p entry with ⟨w, hw, cover⟩ | off
      · have no := List.all_eq_true.mp (h.waits.allows w hw).2.2 q prot
        have no := ov_apart_of_covers (by simpa using no) (ov_covers_refl q) cover
        unfold Place.overlaps at no ⊢
        rw [Bool.or_comm]
        exact no
      · exact ov_overlaps_of_root fun same => off (by rw [same]; exact foot)⟩
    exact ⟨kept_of_apart apart, ⟨t, typed'⟩, .inl apart⟩
  obtain ⟨x, u, rfl, decl, prim⟩ := unprotected hq prot
  have kept : (limits d).kept (Place.binding g.act x) := whole_kept out
  refine ⟨kept, ⟨t, typed'⟩, ?_⟩
  by_cases hit : ∃ p, RowEdits.Entry d p ∧ (∀ c, p.root ≠ .constant c) ∧ p.overlaps (Place.binding g.act x) = true
  · right
    obtain ⟨p, ⟨e, he, writes, z, selected, cover⟩, nc, over⟩ := hit
    have proot : p.root = (Place.binding g.act x).root := by
      by_cases same : p.root = (Place.binding g.act x).root
      · exact same
      · rw [ov_overlaps_of_root same] at over
        cases over
    obtain ⟨o, mem, rfl, _⟩ := entry_hole d.toRowContext he writes selected []
    have oroot : o.root = .binding g.act x :=
      (ov_covers_iff.mp (ov_covers_trans (ov_covers_below o _) cover)).1.symm.trans proot
    obtain ⟨t', fit, typedO⟩ := entry_end d mem
    have addressQ := CallFill.address_of_typed (fun c eq => by cases eq)
      (by rw [show (Place.binding g.act x).root = .binding g.act x from rfl, h.own_type decl]; rfl)
      (h.own_typed decl d.store)
    have same : o = Place.binding g.act x := h.primitive_whole decl prim oroot typedO
    rw [same] at typedO fit
    have addressO := CallFill.address_of_typed (fun c eq => by cases eq)
      (by rw [show (Place.binding g.act x).root = .binding g.act x from rfl, h.own_type decl]; rfl)
      ((Bool.or_eq_true_iff.mp typedO).resolve_right (by
        rw [show wordTyped d.R.tc d.store (startTy d.toRowContext) t' (Place.binding g.act x) = false from wordTyped_root]
        simp))
    obtain rfl := Option.some.inj (addressO.symm.trans addressQ)
    have law := lawful d.toRowWhole
    intro v value
    cases v with
    | ref | range => rfl
    | owned v =>
      cases free : (exemptUnder (Place.binding g.act x) d.ctl.pendingDest).contains [] with
      | false =>
        obtain ⟨v', value', fits⟩ := holdsFit_get fit free
        obtain rfl := Held.owned.inj (Option.some.inj (value.symm.trans value'))
        exact primitive_released law prim fits free
      | true =>
        obtain ⟨l, hl, cover⟩ := covers_of_exempt free
        have eq : l = Place.binding g.act x := by
          obtain ⟨root, path⟩ := l
          obtain ⟨sameRoot, pre⟩ := ov_covers_iff.mp cover
          have nil : path = [] := List.prefix_nil.mp pre
          have sameRoot : Root.binding g.act x = root := sameRoot
          rw [nil, ← sameRoot]
          rfl
        rw [eq] at hl
        rcases RowOwners.dest_holds d hl with ⟨y, own⟩ | empty | ⟨_, _, copied⟩
        · exact (out.own y (congrArg Place.root own)).elim
        · rw [empty] at value
          cases value
        · exact (copied.value v value).2
  · left
    refine ⟨out, fun p entry nc => ?_⟩
    cases over : p.overlaps (Place.binding g.act x) with
    | false => rfl
    | true => exact (hit ⟨p, entry, nc, over⟩).elim

/-- A valid reference is held by a binding that is not live. -/
theorem holder_dead (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a = true)
    {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) : z.name ∉ a.live := by
  obtain ⟨G, share⟩ := share
  rcases RowShares.witness_of_shared share mem valid with ⟨_, _, _, ref⟩ | ⟨w, known, _⟩
  · exact h.ref_dead (.inl (RowOperands.isRef_decl ref))
  · exact h.ref_dead (.inl (RowEditClass.qualified_ref known.2.2.2.2.1))

/-! ### What the frame holds -/

/-- Where the frame holds a reference into a state, the row begins no
statement. -/
theorem outside_state (begins : d.node.beginsAtomic = true) : b.refsOutsideState g.act a d.m.store = true := by
  have sources := (d.toRowWhole.outside_state d.reached).1
  unfold atomicSources at sources
  have first := (Bool.and_eq_true_iff.mp sources).1
  simp only [begins, Bool.not_true, Bool.false_or, Bool.and_eq_true] at first
  have all := first.2
  unfold callersOutsideState at all
  have here := List.all_eq_true.mp all g (by
    rw [h.stack]
    exact h.low g List.mem_cons_self)
  have node : nodeAt? d.R.tc d.R.prog d.R.pr fn r =
      some (ctxAt d.R.tc (d.R.pr fn) b r, a, b.nodes[r]'h.waits.inside) := by
    simp [nodeAt?, h.waits.body, Realized.ins_of_stateAt h.waits.body h.waits.state,
      List.getElem?_eq_getElem h.waits.inside, ctxAt]
  simp only [h.waits.point, Option.bind_some, node] at here
  exact here

theorem entry_no_begin {k : Nat} {x : String} {t : Ty} (param : b.params[k]? = some (x, t, .ref)) {v : Held}
    (root : d.m.store.root? (.binding g.act (entryName x)) = some v) (hq : q ∈ v.targets.getD []) {o : ObjId}
    (state : q.root = .state o) : d.node.beginsAtomic = false := by
  refine Bool.eq_false_iff.mpr fun begins => ?_
  have all := (Bool.and_eq_true_iff.mp (h.outside_state begins)).1
  have one := List.all_eq_true.mp all k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp param).1)
  simp only [param, root, Option.all_some] at one
  have no : false = true := Held.allStates_at one (.inl hq) state
  cases no

theorem holder_no_begin {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {v : Held}
    (root : d.m.store.root? (.binding g.act z.name) = some v)
    (hq : q ∈ v.targets.getD [] ∨ v.basePlace = some q) {o : ObjId}
    (state : q.root = .state o) : d.node.beginsAtomic = false := by
  refine Bool.eq_false_iff.mpr fun begins => ?_
  have all := (Bool.and_eq_true_iff.mp (h.outside_state begins)).2
  have one := List.all_eq_true.mp all z mem
  simp only [valid, Option.isSome_none, Bool.false_or, root, Option.all_some] at one
  have no : false = true := Held.allStates_at one hq state
  cases no

/-- A valid holder's location has no referent step in its known path or
below its target. -/
theorem paths {z : Holder Ty} (mem : z ∈ a.holders) {l : Loc Ty} (hl : l ∈ z.targets) :
    Joins.Resolved l ∧ l.suffixResolved := state_paths d.reached h.waits.body h.waits.state z mem l hl

/-- No edit of the row is in a binding a valid reference of the frame is read
through. -/
theorem still_read {z : Holder Ty} (mem : z ∈ a.holders) {w : RowSelection Ty}
    (known : w.Known d.R.tc (d.R.val d.m g) g.act d.m.store (startTy d.toRowContext) b z) :
    ∀ n ∈ readThrough z.name w.loc.root, (limits d).still (.binding g.act n) :=
  WaitingKept.still_read (fun _ ref => h.still (h.ref_dead ref))
    (fun _ q _ root => (reference_name d.reached d.running h.suf h.waits.point h.waits.body (ts := [q]) root rfl).read)
    (h.paths mem known.2.2.1).1 known

/-- No location of a reference of the frame reads through a reference. -/
theorem resolved : ∀ z ∈ a.holders, ∀ l ∈ z.targets, Joins.Resolved l :=
  fun _ mem _ hl => (h.paths mem hl).1

/-- Each binding of an atomic statement of the frame may hold a reference. -/
theorem binders : ∀ n ∈ b.atomicBinders, ReferenceNames.ReadUnder b n :=
  fun _ mem => .inl (Guards.binder_ref d.reached.1.2.2.2.1 h.waits.body mem)

/-- The range references of the store before the row hold distinct slots of their bases. -/
theorem start_ranges : rangesWellFormed d.m.store = true := by
  have all := d.history.agree.2 d.running.2.1 d.strand d.st d.running.2.2.1
  rw [d.running.2.2.2.1, h.stack] at all
  obtain ⟨⟨_, _, _, _, _, _, _, held⟩, _⟩ := all
  exact ExitOthers.rangesWellFormed_of_frameAgrees held

/-- What a valid reference of the frame selects it selects after the row as
well. -/
theorem known_after (share : ∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a)
    {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) :
    (∃ w : RowSelection Ty, w.Known d.R.tc (d.R.val d.m g) g.act d.m.store (startTy d.toRowContext) b z ∧
      w.Known d.R.tc (d.R.val d.m g) g.act d.store (startTy d.toRowContext) b z) ∨
    ∃ G v, d.m.store.root? (.binding g.act z.name) = some v ∧ v.intoFrozen = true ∧ b.isRef z.name = true ∧
      FrozenAt d.R.tc (d.R.val d.m g) d.store (startTy d.toRowContext) b g.act G z v := by
  obtain ⟨G, full⟩ := share
  rcases RowShares.witness_of_shared full.1 mem valid with ⟨v, root, inside, ref⟩ | ⟨w, known, _⟩
  · obtain ⟨ts, targets⟩ : ∃ ts, v.targets = some ts := by
      cases v with
      | owned => cases inside
      | ref | range => exact ⟨_, rfl⟩
    exact .inr ⟨G, v, root, inside, ref, frozen_after (lawful d.toRowWhole) (chain d) h.start_ranges
      (fun x may => h.still (h.ref_dead may)) h.binders (h.resolved z mem)
      (fun _ hy => h.key_kept mem valid root targets full hy) ((full.2.1 z mem valid v root).2 inside ref)⟩
  · obtain ⟨keptTargets, keptBase⟩ := h.holder_kept mem valid known
    exact .inl ⟨w, known, WaitingKept.known_after (lawful d.toRowWhole) (chain d) (fun x ref => h.still (h.ref_dead ref))
      (fun x q _ root => (reference_name d.reached d.running h.suf h.waits.point h.waits.body (ts := [q]) root rfl).read)
      (h.resolved z mem) known keptTargets keptBase⟩

/-- A valid reference of the frame and one of its locations, which selects after
the row what it did; the row keeps the places. -/
theorem holds_after (share : ∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a)
    {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) : ∃ v ts u,
      d.m.store.root? (.binding g.act z.name) = some v ∧ d.store.root? (.binding g.act z.name) = some v ∧
        v.targets = some ts ∧ b.decl? z.name = some (u, .ref) ∧ (∀ q ∈ ts, (limits d).kept q) ∧
        (∀ q ∈ v.base, (limits d).kept (q.below [Layout.slots])) ∧
        ∃ l ∈ z.targets, locHolds d.R.tc (d.R.val d.m g) d.store g.act l ts v.base = true := by
  rcases h.known_after share mem valid with ⟨w, known, after⟩ | ⟨G, v, root, inside, ref, frozen⟩
  · obtain ⟨keptTargets, keptBase⟩ := h.holder_kept mem valid known
    obtain ⟨u, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
    exact ⟨_, _, u, known.1, after.1, known.2.1, decl, keptTargets, keptBase, w.loc, after.2.2.1, after.2.2.2.1⟩
  · obtain ⟨u, decl⟩ := RowOperands.isRef_decl ref
    have now := (h.same (h.ref_dead (.inl ⟨u, decl⟩))).trans root
    obtain ⟨v', ts, _, root', targets, _, l, hl, holds⟩ := Stands.holds (.inr ⟨G, v, now, inside, ref, frozen⟩)
    obtain rfl := Option.some.inj (now.symm.trans root')
    obtain ⟨places, base⟩ := frozen_places h.start_ranges root inside
    exact ⟨_, ts, u, root, now, targets, decl, fun q hq => h.frozen_kept (places q (by rw [targets]; exact hq)),
      fun q hq => h.frozen_kept (z := q.below [Layout.slots]) (base q hq), l, hl, holds⟩

/-- The edits of the row respect what the frame must keep. -/
theorem carries (left : ∀ q ∈ L, Left d q)
    (share : ∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a)
    (nd : (d.store.roots.map (·.1)).Nodup)
    (old : frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext) b g.act L [] a = true) :
    Carries (limits d) d.R.tc (d.R.val d.m g) (startTy d.toRowContext) (d.R.rootTy d.st.frames d.store) d.m.store d.store
      d.m.trace (d.m.afterRow d.strand d.store d.events).trace b g.act a L (d.ctl.pendingDest ++ L) := by
  have after := fun (z : Holder Ty) (mem : z ∈ a.holders) (valid : z.invalid = none) => h.holds_after share mem valid
  obtain ⟨G, full⟩ := share
  unfold frameAgrees at old
  simp only [Bool.and_eq_true] at old
  obtain ⟨⟨⟨_, own⟩, ⟨rows, _⟩, wf⟩, _⟩ := old
  have holes : ∀ q ∈ L, ∃ t, typedAt d.R.tc d.store (startTy d.toRowContext) t q = true := fun q hq => (left q hq).typed
  exact {
    law := lawful d.toRowWhole
    chain := chain d
    nd
    ranges := (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2
    own := fun x live => h.live_own live
    machine := fun x machine => h.machine_dead machine
    declared := fun x u decl => h.own_type decl
    still := fun x dead => h.still dead
    live := fun x _ => whole_kept (h.outside (Foot.own x))
    entries := fun x row v root z hz => h.entry_kept rows wf row root hz
    entryTypes := fun i x u param v root z hz =>
      end_types fun o state => h.entry_no_begin param root hz state
    resolved := h.resolved
    named := fun x q _ root => (reference_name d.reached d.running h.suf h.waits.point h.waits.body
      (ts := [q]) root rfl).read
    holders := by
      intro z mem valid
      obtain ⟨v, ts, u, root, _, targets, decl, kept, _, l, hl, holds⟩ := after z mem valid
      exact ⟨v, ts, u, root, targets, decl, fun q hq => ⟨kept q hq, end_types fun o state =>
        h.holder_no_begin mem valid root (.inl (by simpa [targets] using hq)) state⟩, l, hl, holds⟩
    keys := by
      intro z mem valid v root y hy
      obtain ⟨_, _, _, root', _, targets, _⟩ := after z mem valid
      obtain rfl := Option.some.inj (root'.symm.trans root)
      exact h.key_kept mem valid root targets full hy
    valid := by
      intro z mem valid ref
      obtain ⟨_, _, u, root, _, targets, decl, keptTargets, keptBase, _⟩ := after z mem valid
      obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt d.reached _ _ _ root targets
      exact row_valid (w := ⟨v, ts, .path ⟨.constant "", []⟩⟩) (respects d) (h.still (h.ref_dead (.inl ⟨u, decl⟩)))
        keptTargets keptBase
        (fun _ hy => h.key_kept mem valid root targets full hy) last ref
    fit := fun z u kept typed fits => kept_fit (respects d) (fun _ mem => mem) kept typed fits holes
    word := fun z u kept word fits => kept_word (respects d) (fun _ mem => mem) kept word fits
    quiet := by
      intro q hq x root v value
      have out : ∀ y, q ≠ Place.binding d.f.act y := fun y eq =>
        (h.outside (Foot.own (R := d.R) (rest := rest) x)).own y (root.symm.trans (congrArg Place.root eq))
      rcases List.mem_append.mp hq with pending | hole
      · cases v with
        | ref | range => rfl
        | owned v =>
          rcases RowOwners.dest_holds d pending with ⟨y, own⟩ | empty | ⟨_, _, copied⟩
          · exact (out y own).elim
          · rw [empty] at value
            cases value
          · exact (copied.value v value).2
      · rcases (left q hole).2.2 with apart | quiet
        · rw [(chain d).value apart] at value
          have was := List.all_eq_true.mp (Bool.and_eq_true_iff.mp own).2 q hole
          simpa [root, value] using was
        · exact quiet v value }

/-- The frame agrees with its state after the row, but at the places written
later. -/
theorem agrees (left : ∀ q ∈ L, Left d q)
    (share : ∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a)
    (nd : (d.store.roots.map (·.1)).Nodup)
    (old : frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d.toRowContext) b g.act L [] a = true) :
    frameAgrees d.R.tc (d.R.val d.m g) d.store (d.m.afterRow d.strand d.store d.events).trace
      (d.R.rootTy d.st.frames d.store) b g.act (d.ctl.pendingDest ++ L) [] a = true :=
  (h.carries left share nd old).agrees old

/-! ### The places written later -/

/-- No valid reference of the frame selects a place strictly inside one the
row's control writes later. -/
theorem selects_no_dest {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {w : RowSelection Ty}
    (known : w.Known d.R.tc (d.R.val d.m g) g.act d.m.store (startTy d.toRowContext) b z) (hq : q ∈ d.ctl.pendingDest) :
    w.held.selectsInside q = false := by
  obtain ⟨keptTargets, keptBase⟩ := h.holder_kept mem valid known
  obtain ⟨root, targets, _, _, qualified, _⟩ := known
  obtain ⟨types, base⟩ := RowEditAccess.targets_typed targets qualified
  have outside : ∀ x : Place, q.covers x = true → ExitHistory.Selects w.targets w.held.base x.root →
      Outside d q.root := by
    intro x cover sel
    rw [← (ov_covers_iff.mp cover).1]
    exact h.outside (holder_foot d.reached d.running h.suf h.waits.point h.waits.body h.waits.state mem valid
      root targets (.inl sel))
  refine Bool.eq_false_iff.mpr fun inside => ?_
  cases held : w.held with
  | owned o =>
    rw [held] at inside
    cases inside
  | ref x =>
    rw [held] at inside targets
    have hx : x ∈ w.targets := by
      rw [← Option.some.inj targets]
      exact List.mem_singleton_self _
    simp only [Held.selectsInside, Bool.and_eq_true, bne_iff_ne] at inside
    obtain ⟨cover, ne⟩ := inside
    have lt : q.path.length < x.path.length := by
      obtain ⟨same, pre⟩ := ov_covers_iff.mp cover
      refine Nat.lt_of_le_of_ne pre.length_le fun len => ne ?_
      have path := pre.eq_of_length len
      obtain ⟨xr, xp⟩ := x
      obtain ⟨qr, qp⟩ := q
      simp only at same path
      rw [same, path]
    rcases types x hx with address | word
    case inr =>
      obtain ⟨c, ws, T, rfl, path, address⟩ := wordPos_iff.mp word
      obtain ⟨plain, ⟨i, rfl, _⟩ | ⟨n, e, rfl, el, keyed, _⟩⟩ := wordPath_shape path
      rotate_left
      · have out := outside _ cover (.inl ⟨_, hx, rfl⟩)
        have kept := keptTargets _ hx
        rw [below_two] at cover ne lt kept
        rcases cover_one ((cover_one cover).resolve_right (fun eq => ne eq.symm)) with above | rfl
        · exact dest_above (respects d) h.writes hq out kept cover lt address above (.inl plain)
        · exact dest_table (respects d) h.writes hq out kept cover lt address plain el keyed
      exact dest_above (respects d) h.writes hq (outside _ cover (.inl ⟨_, hx, rfl⟩)) (keptTargets _ hx) cover lt address
        ((cover_one cover).resolve_right (fun eq => ne eq.symm)) (.inl plain)
    obtain ⟨T, address⟩ := address
    exact dest_above (respects d) h.writes hq (outside x cover (.inl ⟨x, hx, rfl⟩)) (keptTargets x hx) cover lt
      address cover (.inr lt)
  | range o es =>
    have ho : o ∈ w.held.base := by
      rw [held]
      rfl
    rw [held] at inside
    have cover : q.covers o = true := inside
    obtain ⟨T, storage⟩ := base o ho
    obtain ⟨address, plain, _⟩ := RowEdit.storage_facts storage
    exact dest_above (respects d) h.writes hq (outside o cover (.inr ⟨o, ho, rfl⟩)) (keptBase o ho)
      (ov_covers_trans cover (ov_covers_below o _))
      (Nat.lt_of_le_of_lt (ov_covers_iff.mp cover).2.length_le below_lt) address cover (.inl plain)

/-- A place the frame above saves for its return is still ready for it. -/
theorem position (hq : q ∈ above.dests) {t : Ty}
    (old : pendingPosition d.R.tc d.m.store (d.R.rootTy (g :: rest) d.m.store) t q = true) :
    pendingPosition d.R.tc d.store (d.R.rootTy (g :: rest) d.store) t q = true := by
  obtain ⟨typed, both⟩ := Bool.and_eq_true_iff.mp old
  obtain ⟨filled, both⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨last, nf⟩ := Bool.and_eq_true_iff.mp both
  have kept := (h.dest_left hq (pending_unfrozen old) typed).1
  have root := suffix_root d.reached (strand (d := d)) h.suf typed
  rw [types_kept d.reached d.running d.ran d.point d.body d.atNode (fun k hk => h.suf.subset hk)
    fun k hk act => ((h.outside (Foot.mono (xs := [k]) (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hk) (Foot.own ""))).own "" (by rw [act])).elim]
  refine Bool.and_eq_true_iff.mpr ⟨(chain d).typed kept typed,
    Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨((chain d).last kept).trans last, nf⟩⟩⟩
  rw [← filled_root root, (chain d).filled kept, filled_root root]
  exact filled

/-- The frame still protects its references and return places for the frames
above it. -/
theorem pending {holes : List Place}
    (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d.toRowContext) b g.act G a = true)
    (old : d.R.PendingHeld d.m g rest (holes ++ above.dests) above) :
    (d.R.valuedAt d.m).PendingHeld (d.m.afterRow d.strand d.store d.events) g rest
      (d.ctl.pendingDest ++ holes ++ above.dests) above := by
  obtain ⟨inner, ready, distinct⟩ := old
  refine ⟨?_, ?_, distinct⟩
  · refine ⟨fn, r, b, a, h.waits.point, h.waits.body, h.waits.state, fun z mem valid v root => ?_⟩
    rw [Machine.afterRow_store] at root
    obtain ⟨fn', r', b', a', point, body, state, all⟩ := inner
    rw [h.waits.point] at point
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point)
    rw [h.waits.body] at body
    obtain rfl := Option.some.inj body
    rw [h.waits.state] at state
    obtain rfl := Option.some.inj state
    rw [h.same (h.holder_dead share mem valid)] at root
    rw [List.append_assoc]
    refine List.all_eq_true.mpr fun q hq => ?_
    rcases List.mem_append.mp hq with later | hole
    · obtain ⟨G, shared⟩ := share
      rcases RowShares.witness_of_shared shared mem valid with ⟨v', root', inside, _⟩ | ⟨w, known, _⟩
      · obtain rfl := Option.some.inj (root'.symm.trans root)
        rw [frozen_clear inside (d.pendingUnfrozen later)]
        rfl
      · obtain rfl := Option.some.inj (known.1.symm.trans root)
        rw [h.selects_no_dest mem valid known later]
        rfl
    · exact List.all_eq_true.mp (all z mem valid v root) q hole
  · intro i q hq
    obtain ⟨fa, ja, ba, t, point, body, result, position⟩ := ready i q hq
    refine ⟨fa, ja, ba, t, point, body, result, ?_⟩
    rw [Machine.afterRow_store]
    exact h.position (List.mem_of_getElem? hq) position

end Here

end WaitingKept
end Kernel
