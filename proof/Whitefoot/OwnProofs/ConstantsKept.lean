module

public import Whitefoot.ConcurrencyProof.ShiftWalk
public import Whitefoot.ConcurrencyProof.TraceKinds
public import Whitefoot.OwnProofs.Common

/-!
# No step changes a named constant

A named constant's root holds, from the start of an execution, the value the
code gives it (`Machine.start`), and every machine the execution reaches
holds the same value there (`reaches_keeps_constants`). A constant's root
admits reads only (`Access.admitted`), so no write, consumption or claim of a
row or of a lifecycle step reaches it; a call or a start binds only
bindings; a creation sets only its object's root; and a release a strand
owes is of a place whose root is no constant's, since a scope exit queues
only releases whose places admit their consumption (`ReleasesAdmitted`), an
end of life queues only its object's root, and a close gives a state only to
a place whose root admits the write (`PendingApart`). The proof is one walk
over every kind of step (`StepWalk`).

For the same reasons no access an execution records writes a place under a
constant's root (`reaches_spares_constants`), a queued release and a close's
receiver included, whose events no admission is asked of when they are made.

So the store the execution starts with holding the program's named constants
(`constantsHeld`) holds of every store the execution reaches
(`constantsHeld_reached`).
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- Whether a root is a named constant's. -/
def Root.isConstant : Root → Bool
  | .constant _ => true
  | _ => false

/-- An object's root is no named constant's. -/
theorem ObjKind.root_not_constant (k : ObjKind) (o : ObjId) : (k.root o).isConstant = false := by
  cases k <;> rfl

/-- Whether a step owed touches no constant: a release is of a place whose
root is no constant's, and an end of life gives the state to no constant's
place. -/
def Pending.apart : Pending → Prop
  | .release p _ => p.root.isConstant = false
  | .endOfLife _ r => ∀ d, r = some d → d.root.isConstant = false
  | .drop _ => True

/-- An event that is no write of a place under a named constant's root. -/
def EvKind.spares : EvKind → Prop
  | .access a => a.writes = true → a.place.root.isConstant = false
  | _ => True

namespace ConstantsKept

/-- Whether a second store holds what a first holds at every named constant's
root. -/
def ConstsSame (s t : Store) : Prop := ∀ x, t.root? (.constant x) = s.root? (.constant x)

theorem ConstsSame.refl (s : Store) : ConstsSame s s := fun _ => rfl

theorem ConstsSame.trans {s t u : Store} (h₁ : ConstsSame s t) (h₂ : ConstsSame t u) : ConstsSame s u :=
  fun x => (h₂ x).trans (h₁ x)

theorem ConstsSame.of_eq {s t : Store} (h : t = s) : ConstsSame s t := by
  subst h
  exact ConstsSame.refl _

/-- An access that is no read and that its root admits is of no constant's
root. -/
theorem Access.admitted_not_constant {a : Access} {hs : List ObjId} (h : a.admitted hs = true)
    (hk : a.kind ≠ .read) : a.place.root.isConstant = false := by
  cases hr : a.place.root with
  | constant x => simp [Access.admitted, hr, hk] at h
  | _ => rfl

/-- A defined access that is no read is of no constant's root. -/
theorem Access.defined_not_constant {a : Access} {s : Store} {hs : List ObjId} (h : a.defined s hs = true)
    (hk : a.kind ≠ .read) : a.place.root.isConstant = false := by
  simp only [Access.defined, Bool.and_eq_true] at h
  exact Access.admitted_not_constant h.2 hk

/-- Setting a root that is no constant's keeps every constant. -/
theorem Store.setRoot_consts {s : Store} {r : Root} (w : Option Held) (hr : r.isConstant = false) :
    ConstsSame s (s.setRoot r w) := fun x =>
  Store.root?_setRoot_other s w (fun e => by subst e; simp [Root.isConstant] at hr)

/-- A write of a place under a root that is no constant's keeps every
constant. -/
theorem Store.put_consts {s t : Store} {p : Place} {w : Option Held} (h : s.put p w = some t)
    (hr : p.root.isConstant = false) : ConstsSame s t := by
  simp only [Store.put] at h
  split at h
  · cases h
    exact Store.setRoot_consts _ hr
  · split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Store.setRoot_consts _ hr
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Store.setRoot_consts _ hr
    · cases h

/-- Ending an activation keeps every constant. -/
theorem Store.dropActivation_consts (s : Store) (act : ActId) : ConstsSame s (s.dropActivation act) := by
  intro x
  simp only [Store.dropActivation, Store.root?]
  rw [own_find?_filter_of_keeps]
  rintro ⟨r, h⟩ hy
  have e : r = .constant x := by simpa using hy
  subst e
  rfl

/-- Each step of a fold that keeps every constant keeps them all. -/
theorem foldl_consts {β : Type} (f : Store → β → Store) (hf : ∀ s b, ConstsSame s (f s b)) :
    ∀ (l : List β) (s : Store), ConstsSame s (l.foldl f s)
  | [], s => ConstsSame.refl s
  | b :: l, s => (hf s b).trans (foldl_consts f hf l (f s b))

/-- Binding a call's arguments keeps every constant. -/
theorem bindArgs_consts (store : Store) (act : ActId) (args : List (String × Held)) :
    ConstsSame store (bindArgs store act args) := by
  unfold bindArgs
  have hb : ConstsSame store (store.beginActivation act) := fun _ => rfl
  refine hb.trans (foldl_consts _ ?_ args _)
  intro s b
  obtain ⟨x, v⟩ := b
  exact Store.setRoot_consts (some v) rfl

/-- A row's execution keeps every constant: each write, consumption and
claim it makes is admitted. -/
theorem execRow_consts (r : StrandReach) (row : Row P) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control P} (h : execRow r row s acc = .ok s' evs ctl) : ConstsSame s s' := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · exact ih _ h
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ hd _ hp
      exact (Store.put_consts hp (Access.defined_not_constant hd (by simp))).trans (ih _ h)
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd hp
      exact (Store.put_consts hp (Access.defined_not_constant hd (by simp))).trans (ih h)
    · cases h
  | claim p u k ih =>
    simp only [execRow] at h
    split at h
    · rename_i old hd hg
      split at h
      · exact ih _ h
      · split at h
        · rename_i _ hp
          exact (Store.put_consts hp (Access.defined_not_constant hd (by simp))).trans (ih _ h)
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact ConstsSame.refl _

/-! ## Events that write no constant -/

theorem spares_of_still {k : EvKind} (h : k.writes = false) : k.spares := by
  cases k with
  | access a =>
    intro w
    have h : a.writes = false := h
    rw [h] at w
    cases w
  | _ => exact True.intro

theorem spares_access {a : Access} (h : a.place.root.isConstant = false) : (EvKind.access a).spares :=
  fun _ => h

theorem spares_read (p : Place) : (EvKind.access { kind := .read, place := p }).spares :=
  spares_of_still (by simp [EvKind.writes, Access.writes])

theorem spares_one {k : EvKind} (h : k.spares) : ∀ x ∈ [k], x.spares := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

theorem spares_cons {k : EvKind} {ks : List EvKind} (h : k.spares) (hs : ∀ x ∈ ks, x.spares) :
    ∀ x ∈ k :: ks, x.spares := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx

theorem spares_accesses {acts : List ActId} {ks : List EvKind}
    (reads : ∀ k ∈ ks, ∃ a ∈ acts, ∃ j, k = .access { kind := .read, place := copyPlace a j }) :
    ∀ k ∈ ks, k.spares := by
  intro k hk
  obtain ⟨_, _, _, rfl⟩ := reads k hk
  exact spares_read _

theorem spares_reads (acts : List ActId) (x : CellPart) :
    ∀ k ∈ acts.map (fun a => EvKind.access { kind := .read, place := x.copy a }), k.spares := by
  intro k hk
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
  exact spares_read _

/-- The events of a write of a place under a root that is no constant's. -/
theorem spares_ofWrite {a : Access} {p : Place} {v : Held} (h : a.place.root.isConstant = false) :
    ∀ e ∈ RowEvent.ofWrite a p v, e.toEvKind.spares := by
  intro e he
  unfold RowEvent.ofWrite at he
  split at he
  · rcases List.mem_cons.mp he with rfl | he
    · exact spares_access h
    · rw [List.mem_singleton.mp he]
      exact True.intro
  · rw [List.mem_singleton.mp he]
    exact spares_access h

theorem spares_append {acc evs : List RowEvent} (h : ∀ e ∈ acc, e.toEvKind.spares)
    (h' : ∀ e ∈ evs, e.toEvKind.spares) : ∀ e ∈ acc ++ evs, e.toEvKind.spares :=
  fun e he => (List.mem_append.mp he).elim (h e) (h' e)

theorem spares_push {acc : List RowEvent} (h : ∀ e ∈ acc, e.toEvKind.spares) {a : Access} {v : Option Held}
    (ha : (EvKind.access a).spares) : ∀ e ∈ acc ++ [.access a v], e.toEvKind.spares := by
  refine spares_append h fun e he => ?_
  rw [List.mem_singleton.mp he]
  exact ha

/-- A row records no write of a constant: each write, consumption and claim
it makes is admitted. -/
theorem execRow_spares (r : StrandReach) (row : Row P) {s s' : Store} {acc evs : List RowEvent}
    {ctl : Control P} (h : execRow r row s acc = .ok s' evs ctl) (old : ∀ e ∈ acc, e.toEvKind.spares) :
    ∀ e ∈ evs, e.toEvKind.spares := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · exact ih _ h (spares_push old (spares_read _))
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ _ hd _ _
      exact ih _ h (spares_push old (spares_access (Access.defined_not_constant hd (by simp))))
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      exact ih h (spares_append old (spares_ofWrite (Access.defined_not_constant hd (by simp))))
    · cases h
  | claim p u k ih =>
    simp only [execRow] at h
    split at h
    · rename_i _ hd _
      have more := fun v => spares_push (v := v) old (spares_access (Access.defined_not_constant hd (by simp)))
      split at h
      · exact ih _ h (more _)
      · split at h
        · exact ih _ h (more _)
        · cases h
    · cases h
  | outside => cases h
  | finish => cases h; exact old

/-- Whether no access a machine has recorded writes a constant. -/
def Spares (m : Machine P) : Prop := KindsAll EvKind.spares m

theorem Spares.emit {m : Machine P} {y : StrandId} {ks : List EvKind} (hs : ∀ k ∈ ks, k.spares)
    (h : Spares m) : Spares (m.emit y ks) := KindsAll.emit hs h

theorem Spares.claims {m : Machine P} (h : Spares m) (accs : List Access) : Spares (m.noteClaims accs) :=
  KindsAll.claims h accs

theorem Spares.mark {m : Machine P} (h : Spares m) (n : Nat) : Spares (m.markHost n) := KindsAll.mark h n

/-! ## Steps owed -/

/-- Whether every step every strand of a machine owes touches no constant. -/
def PendingApart (m : Machine P) : Prop := ∀ t ∈ m.strands, ∀ e ∈ t.pending, e.apart

theorem PendingApart.of_strands {m n : Machine P} (e : n.strands = m.strands) (h : PendingApart m) :
    PendingApart n := by
  intro t ht
  rw [e] at ht
  exact h t ht

/-- A strand of a machine whose stepping strand's record is replaced is that
record or a strand of the machine. -/
theorem mem_setStrand {m : Machine P} {st t : Strand P} (h : t ∈ (m.setStrand st).strands) :
    t = st ∨ t ∈ m.strands := by
  have h' : t ∈ m.strands.map (fun x => if x.id == st.id then st else x) := h
  obtain ⟨y, hy, e⟩ := List.mem_map.mp h'
  split at e
  · exact .inl e.symm
  · subst e
    exact .inr hy

theorem PendingApart.set {m : Machine P} {st : Strand P} (h : PendingApart m)
    (hs : ∀ e ∈ st.pending, e.apart) : PendingApart (m.setStrand st) := by
  intro t ht
  rcases mem_setStrand ht with rfl | ht
  · exact hs
  · exact h t ht

theorem PendingApart.append {m n : Machine P} {new : Strand P} (h : PendingApart m)
    (e : n.strands = m.strands ++ [new]) (hn : new.pending = []) : PendingApart n := by
  intro t ht
  rw [e] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  · obtain rfl := List.mem_singleton.mp ht
    rw [hn]
    intro _ he
    cases he

/-- A machine that keeps another's constants and strands, and records no write
of a constant where the other did not. -/
structure Keeps (m n : Machine P) : Prop where
  consts : ConstsSame m.store n.store
  strands : n.strands = m.strands
  clean : Spares m → Spares n

theorem Keeps.refl (m : Machine P) : Keeps m m := ⟨ConstsSame.refl _, rfl, fun h => h⟩

theorem Keeps.trans {m n u : Machine P} (h₁ : Keeps m n) (h₂ : Keeps n u) : Keeps m u :=
  ⟨h₁.consts.trans h₂.consts, h₂.strands.trans h₁.strands, fun h => h₂.clean (h₁.clean h)⟩

theorem emit_consts (m : Machine P) (y : StrandId) (ks : List EvKind) :
    ConstsSame m.store (m.emit y ks).store :=
  ConstsSame.of_eq (Machine.emit_store _ _ _)

theorem Keeps.emit (m : Machine P) (y : StrandId) (ks : List EvKind) (hs : ∀ k ∈ ks, k.spares) :
    Keeps m (m.emit y ks) :=
  ⟨emit_consts _ _ _, Machine.emit_strands _ _ _, Spares.emit hs⟩

/-- An event that is no access. -/
theorem Keeps.one (m : Machine P) (y : StrandId) (k : EvKind) (h : k.writes = false) :
    Keeps m (m.emit y [k]) :=
  Keeps.emit _ _ _ (spares_one (spares_of_still h))

theorem Keeps.setObj (m : Machine P) (o : ObjId) (ob : Obj) : Keeps m (m.setObj o ob) :=
  ⟨ConstsSame.refl _, rfl, fun h => h⟩

theorem Keeps.setCounts (m : Machine P) (o : StrandId) (c : Counts) : Keeps m (m.setCounts o c) :=
  ⟨ConstsSame.refl _, rfl, fun h => h⟩

theorem Keeps.store {m : Machine P} {t : Store} (h : ConstsSame m.store t) :
    Keeps m ({ m with store := t } : Machine P) :=
  ⟨h, rfl, fun h => h⟩

theorem Keeps.dropActivation (m : Machine P) (act : ActId) : Keeps m (m.dropActivation act) :=
  ⟨Store.dropActivation_consts _ _, rfl, fun h => h⟩

theorem lifecycleWrite_keeps {m n : Machine P} {y : StrandId} {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m y hs p v = .ok n) : Keeps m n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i store hd hp
    cases ok
    have root : p.root.isConstant = false := Access.defined_not_constant hd (by simp)
    refine (Keeps.store (Store.put_consts hp root)).trans (Keeps.emit _ _ _ fun k hk => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    exact spares_ofWrite (a := { kind := .write, place := p }) root e he
  · cases ok

theorem create_keeps {m n : Machine P} {y : StrandId} {hs : List ObjId} {o : ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : Kernel.create m y hs o k w v p = .ok n) : Keeps m n := by
  simp only [Kernel.create] at ok
  have root := ObjKind.root_not_constant k o
  have evs : ∀ e ∈ [EvKind.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }], e.spares :=
    spares_cons (spares_of_still rfl) (spares_one (spares_access root))
  refine Keeps.trans ?_ ((Keeps.emit _ _ _ evs).trans (lifecycleWrite_keeps ok))
  exact ⟨Store.setRoot_consts _ root, rfl, fun h => h⟩

theorem share_keeps {m n : Machine P} {y : StrandId} {hs : List ObjId} {o : ObjId} {p : Place}
    (ok : Kernel.share m y hs o p = .ok n) : Keeps m n := by
  unfold Kernel.share at ok
  split at ok
  · split at ok
    · exact ((Keeps.setObj _ _ _).trans (Keeps.one _ _ (.share o) rfl)).trans (lifecycleWrite_keeps ok)
    · cases ok
  · cases ok

theorem begin_keeps {m n : Machine P} {y : StrandId} {o : ObjId} (ok : beginStatement m y o = .ok n) :
    Keeps m n := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      exact (Keeps.setObj _ _ _).trans (Keeps.one _ _ (.atomicBegin o) rfl)
    · cases ok
  · cases ok

theorem Pending.apart_none (o : ObjId) : (Pending.endOfLife o none).apart := fun _ h => by cases h

/-- The end of a handle keeps every constant, and owes at most the end of its
object's life, whose state goes to the place it was given or to none. -/
theorem endHandle_keeps {m n : Machine P} {y : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (hr : ∀ d, r = some d → d.root.isConstant = false)
    (ok : endHandle m y o r = .ok (n, ps)) : Keeps m n ∧ ∀ e ∈ ps, e.apart := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · split at ok
      · cases ok
        refine ⟨(Keeps.setObj _ _ _).trans (Keeps.one _ _ (.handleEnd o) rfl), ?_⟩
        intro e he
        obtain rfl := List.mem_singleton.mp he
        intro d hd
        split at hd
        · exact hr d hd
        · cases hd
      · cases ok
        exact ⟨(Keeps.setObj _ _ _).trans (Keeps.one _ _ (.handleEnd o) rfl), fun _ he => by cases he⟩

theorem endHandles_keeps : ∀ {os : List ObjId} {m n : Machine P} {y : StrandId} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Keeps m n ∧ ∀ e ∈ ps, e.apart
  | [], _, _, _, _, ok => by
    cases ok
    exact ⟨Keeps.refl _, fun _ he => by cases he⟩
  | o :: os, m, n, y, ps, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        have a := endHandle_keeps (fun _ h => by cases h) first
        have b := endHandles_keeps rest
        exact ⟨a.1.trans b.1, fun e he => (List.mem_append.mp he).elim (a.2 e) (b.2 e)⟩

theorem complete_keeps : ∀ {os : List ObjId} {m n : Machine P} {y : StrandId} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Keeps m n ∧ ∀ e ∈ ps, e.apart
  | [], _, _, _, _, ok => by
    cases ok
    exact ⟨Keeps.refl _, fun _ he => by cases he⟩
  | o :: os, m, n, y, ps, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        have a := endHandle_keeps (fun _ h => by cases h) first
        have b := complete_keeps rest
        exact ⟨((Keeps.one _ _ (.atomicEnd o) rfl).trans a.1).trans b.1,
          fun e he => (List.mem_append.mp he).elim (a.2 e) (b.2 e)⟩

/-- A close consumes an admitted handle place and gives the object's state,
at the end of its life, to a place whose root admits the write. -/
theorem close_keeps {m n : Machine P} {y : StrandId} {hs : List ObjId} {hd d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs hd d = .ok (n, ps)) : Keeps m n ∧ ∀ e ∈ ps, e.apart := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i x t dfd adm get put
    have hn : hd.root.isConstant = false :=
      Access.defined_not_constant (a := { kind := .consume, place := hd }) dfd (by simp)
    have evs : ∀ e ∈ [EvKind.access { kind := .consume, place := hd }, .close x], e.spares :=
      spares_cons (spares_access hn) (spares_one (spares_of_still rfl))
    have dn : d.root.isConstant = false := Access.admitted_not_constant (a := { kind := .write, place := d }) adm (by simp)
    have k := endHandle_keeps (fun d' e => by cases e; exact dn) ok
    exact ⟨((Keeps.store (Store.put_consts put hn)).trans (Keeps.emit _ _ _ evs)).trans k.1, k.2⟩
  · cases ok
  · cases ok

/-- A release of a place whose root is no constant's keeps every constant. -/
theorem release_keeps {m n : Machine P} {walk : Owned → List ObjId} {y : StrandId} {p : Place}
    {ps : List Pending} (hp : p.root.isConstant = false)
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Keeps m n ∧ ∀ e ∈ ps, e.apart := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have base := (Keeps.store (Store.put_consts put hp)).trans (Keeps.emit _ y [.access { kind := .consume, place := p }]
      (spares_one (spares_access hp)))
    cases x with
    | owned v =>
      simp only at ok
      split at ok
      · have e := endHandles_keeps ok
        exact ⟨base.trans e.1, e.2⟩
      · have e := endHandles_keeps ok
        exact ⟨(base.trans (Keeps.emit _ _ _ (spares_one (k := .free v.allocations) True.intro))).trans e.1, e.2⟩
    | _ =>
      cases ok
      exact ⟨base, fun _ he => by cases he⟩
  · cases ok

/-- An object's end of life queues the release of its own root, or gives
its state to a place whose root is no constant's. -/
theorem endOfLife_keeps {m n : Machine P} {y : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (hr : ∀ d, r = some d → d.root.isConstant = false)
    (ok : endOfLife m y o r = .ok (n, ps)) : Keeps m n ∧ ∀ e ∈ ps, e.apart := by
  cases ho : m.obj? o with
  | none => simp [endOfLife, ho] at ok
  | some ob =>
    have base := (Keeps.setObj m o { ob with live := false }).trans
      (Keeps.one _ y (.endOfLife o r.isSome) rfl)
    cases r with
    | none =>
      simp only [endOfLife, ho] at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
          refine ⟨base, ?_⟩
          intro e he
          obtain rfl := List.mem_singleton.mp he
          exact ObjKind.root_not_constant _ _
        · cases ok
    | some rr =>
      have dn := hr rr rfl
      simp only [endOfLife, ho] at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
          · split at ok
            · cases ok
            · rename_i t hput
              cases ok
              have evs : ∀ e ∈ [EvKind.access { kind := .consume, place := ⟨ob.kind.root o, []⟩ },
                  .access { kind := .write, place := rr }], e.spares :=
                spares_cons (spares_access (ObjKind.root_not_constant _ _)) (spares_one (spares_access dn))
              refine ⟨base.trans ((Keeps.store ?_).trans (Keeps.emit _ _ _ evs)), fun _ he => by cases he⟩
              exact (Store.setRoot_consts none (ObjKind.root_not_constant _ _)).trans
                (Store.put_consts hput dn)

/-! ## One walk over every kind of step -/

/-- What a step keeps of the machine `a` it is taken from: every constant,
every step owed touching no constant, on `a` and on the machine built so far,
and that no access recorded writes a constant. -/
structure Kept (a m : Machine P) : Prop where
  consts : ConstsSame a.store m.store
  before : PendingApart a
  now : PendingApart m
  clean : Spares a → Spares m

theorem Kept.refl {a : Machine P} (h : PendingApart a) : Kept a a := ⟨ConstsSame.refl _, h, h, fun c => c⟩

theorem Kept.keeps {a m n : Machine P} (h : Kept a m) (k : Keeps m n) : Kept a n :=
  ⟨h.consts.trans k.consts, h.before, h.now.of_strands k.strands, fun c => k.clean (h.clean c)⟩

/-- The events of a start and of the parameters it binds. -/
theorem spares_start (child : StrandId) (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ EvKind.start child :: bindEvents act args, k.spares :=
  spares_cons (spares_of_still rfl) fun k hk => spares_of_still (StepWalk.stillArgs act args k hk)

/-- Steps owed that a step queues touch no constant. -/
theorem Kept.install {a m : Machine P} {st : Strand P} (h : Kept a m) (hs : ∀ e ∈ st.pending, e.apart) :
    Kept a (m.setStrand st) :=
  ⟨h.consts, h.before, h.now.set hs, fun c => h.clean c⟩

theorem bindArgs_keeps (m : Machine P) (act : ActId) (args : List (String × Held)) :
    Keeps m ({ m with store := bindArgs m.store act args } : Machine P) :=
  Keeps.store (bindArgs_consts _ _ _)

theorem Kept.launch {a : Machine P} {y o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Kept a m →
      Kept a (startMembers m y o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine Kept.launch rest _ (k + 1) ?_
    refine ⟨h.consts.trans ?_, h.before, ?_, fun c => Spares.emit (spares_start _ _ _) (h.clean c)⟩
    · exact (bindArgs_consts _ _ _).trans (emit_consts _ _ _)
    · refine PendingApart.of_strands (Machine.emit_strands _ _ _) ?_
      exact PendingApart.append h.now rfl rfl

theorem Kept.inOrder {a : Machine P} {o : StrandId} {site : Nat} :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat), Kept a m →
      Kept a (inOrderMembers m o site i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    exact Kept.inOrder rest _ (i + 1) (h.keeps ⟨bindArgs_consts _ _ _, rfl, fun c => c⟩)

theorem reduceCell_keeps {m n : Machine P} {y : StrandId} {r : StrandReach} {acts : List ActId} {cl : CellPart} (ok : reduceCell m y r acts cl = .ok n) : Keeps m n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · exact (Keeps.emit _ _ _ (spares_cons (spares_read _) (spares_reads _ _))).trans (lifecycleWrite_keeps ok)
    · cases ok
  · split at ok
    · exact (Keeps.emit _ _ _ (spares_reads _ _)).trans (lifecycleWrite_keeps ok)
    · cases ok
      exact Keeps.emit _ _ _ (spares_reads _ _)

theorem reduceCells_keeps {y : StrandId} {r : StrandReach} {acts : List ActId} {cells : List Cell}
    {m n : Machine P} {i : Nat} (ok : reduceCells m y r acts i cells = .ok n) : Keeps m n :=
  Kernel.reduceCells_keeps (R := Keeps m) ok
    (fun _ reads => Keeps.emit _ _ _ (spares_accesses reads))
    (fun _ _ _ _ g first => g.trans (reduceCell_keeps first))

theorem joinResults_keeps {y : StrandId} {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, joinResults m y r ids = .ok n → Keeps m n
  | [], _, _, ok => by cases ok; exact Keeps.refl _
  | i :: is, m, n, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact joinResults_keeps ok
      | (rename_i _ hw; exact (lifecycleWrite_keeps hw).trans (joinResults_keeps ok))

theorem Kept.retire {a m : Machine P} (h : Kept a m) (g : GuardAttempt P) :
    Kept a (g.retire m) :=
  ⟨h.consts, h.before, fun t mem => h.now t (List.mem_filter.mp mem).1, fun c => h.clean c⟩

/-- Deciding the guard reads its result and clears just the receiving
binding. Retiring member records introduces no new pending release. -/
theorem Kept.guardReturn {a m n : Machine P} {g : GuardAttempt P} {st : Strand P}
    {order : List StrandId} {eff es : List Effect} (h : Kept a m) (hp : st.pending = [])
    (ok : finishGuard order eff m st g = .next n es) : Kept a n := by
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads test
    have safe : ∀ k ∈ g.resultEvents reads, k.spares := by
      unfold GuardAttempt.resultEvents
      intro k hk
      rcases List.mem_append.mp hk with mem | mem
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
        exact StepWalk.evalTest_all (Q := fun v => (EvKind.access v).spares)
          spares_read test (by simp) x hx
      · exact spares_cons (spares_access rfl) (spares_one (spares_of_still rfl)) k mem
    have removed := h.keeps (Keeps.store (Store.setRoot_consts (r := g.result) none rfl))
    have cleared := removed.keeps (Keeps.emit _ st.id _ safe)
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      refine (cleared.keeps (Keeps.emit _ _ _ ?_)).install ?_
      · intro k mem
        obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of mem
        trivial
      · simp [hp]
    · let u := ({ m with store := m.store.setRoot g.result none } : Machine P).emit st.id
        (g.resultEvents reads)
      by_cases ready : g.canRetire u st.id = true
      · rw [ite_eq_left ready] at ok
        cases ok
        exact (cleared.retire g).install (by simp [hp])
      · rw [ite_eq_right ready] at ok
        cases ok

/-- Every kind of step keeps every constant and records no write of one, and
the steps owed touch no constant. -/
theorem constantsWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Kept (P := P)) where
  guardReturn := fun h _ _ _ _ _ hp _ _ _ _ _ _ _ ok => h.guardReturn hp ok
  pending := by
    intro a n x st p es h hs ok _ hp _ _ _ _
    have mem : x ∈ a.strands := List.mem_of_find?_eq_some hs
    have owed := h.before x mem
    rw [hp] at owed
    have hd : p.apart := owed p List.mem_cons_self
    have tail : ∀ e ∈ st.pending, e.apart := fun e he => owed e (List.mem_cons_of_mem _ he)
    cases p with
    | release q walk =>
      simp only [pendingStep] at ok
      split at ok
      · rename_i m' pend rel
        cases ok
        have k := release_keeps hd rel
        refine (Kept.install ⟨h.consts.trans k.1.consts, h.before,
          h.before.of_strands k.1.strands, fun c => k.1.clean (h.clean c)⟩ ?_)
        intro e he
        exact (List.mem_append.mp he).elim (k.2 e) (tail e)
      · cases ok
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok
      · rename_i m' pend life
        cases ok
        have k := endOfLife_keeps hd life
        refine (Kept.install ⟨h.consts.trans k.1.consts, h.before,
          h.before.of_strands k.1.strands, fun c => k.1.clean (h.clean c)⟩ ?_)
        intro e he
        exact (List.mem_append.mp he).elim (k.2 e) (tail e)
      · cases ok
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact (h.keeps ((Keeps.emit _ _ _ fun k hk => spares_of_still (StepWalk.stillExit _ _ k hk)).trans
          (Keeps.dropActivation _ _))).install tail
  row := by
    intro a r code t evs ctl y stamp h ok _
    refine ⟨h.consts.trans ?_, h.before, ?_, fun s => ?_⟩
    · intro x
      simp only [Machine.noteClaims_store, Machine.emit_store]
      exact execRow_consts r code ok x
    · refine PendingApart.of_strands ?_ h.now
      simp only [Machine.noteClaims_strands, Machine.emit_strands]
    · refine Spares.claims (Spares.emit (m := { a with store := t }) ?_ (h.clean s)) _
      intro k hk
      rcases List.mem_append.mp hk with row | boundary
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp row
        have safe := execRow_spares r code ok (fun _ h => absurd h List.not_mem_nil) e he
        cases e <;> exact safe
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp boundary
        exact True.intro
  set := by
    intro a m x st h _ _ owes _ admitted _ _ _
    refine h.install ?_
    intro e he
    cases e with
    | release p w =>
      have adm := (admitted p w he).2
      exact Access.admitted_not_constant adm (by simp)
    | endOfLife o r => exact absurd he (owes o r)
    | drop _ => trivial
  emit := fun h _ still => h.keeps (Keeps.emit _ _ _ fun k hk => spares_of_still (still k hk))
  ended := fun h => ⟨h.consts, h.before, h.now, fun c => h.clean c⟩
  drop := fun h _ _ => h.keeps (Keeps.dropActivation _ _)
  write := fun h ok _ => h.keeps (lifecycleWrite_keeps ok)
  counts := fun h _ _ _ _ => h.keeps (Keeps.setCounts _ _ _)
  call := fun h _ _ => h.keeps (((bindArgs_keeps _ _ _).trans
    (Keeps.emit _ _ _ fun k hk => spares_of_still (StepWalk.stillArgs _ _ k hk))).trans (Keeps.setCounts _ _ _))
  start := by
    intro a m y o entry args dest walk h _ _ _
    refine ⟨h.consts.trans ?_, h.before, ?_, fun c => Spares.emit (spares_start _ _ _) (h.clean c)⟩
    · exact (bindArgs_consts _ _ _).trans (emit_consts _ _ _)
    · refine PendingApart.of_strands (Machine.emit_strands _ _ _) ?_
      exact PendingApart.append h.now rfl rfl
  launch := fun h _ _ => Kept.launch _ _ _ h
  inOrder := fun h _ _ => Kept.inOrder _ _ _ h
  create := fun h _ ok _ _ _ => (h.keeps (create_keeps ok)).keeps (Keeps.setCounts _ _ _)
  share := fun h ok _ _ => h.keeps (share_keeps ok)
  close := by
    intro a m n y hs hd d pend x st h ok _ _ hp _ _ _ _ _ _ _
    have k := close_keeps ok
    exact (h.keeps k.1).install (by rw [hp]; exact k.2)
  begin := fun h ok _ => h.keeps (begin_keeps ok)
  complete := by
    intro a m n y os pend x st h ok _ _ hp _ _ _ _ _
    have k := complete_keeps ok
    exact (h.keeps k.1).install (by rw [hp]; exact k.2)
  reduce := fun h ok _ => h.keeps (reduceCells_keeps ok)
  results := fun h ok _ => h.keeps (joinResults_keeps ok)
  commit := fun h => ⟨h.consts, h.before, h.now, fun c => h.clean c⟩
  note := fun h => ⟨h.consts, h.before, h.now, fun c => h.clean c⟩

/-- The host's steps keep every constant: a production writes only through a
call's arguments, by lifecycle writes, and sets the record of the strand
whose call it concerns in another mode, with the steps it owes. -/
theorem constantsHost (s : StrandId) : HostWalk s (Kept (P := P)) where
  mark := fun h => ⟨h.consts, h.before, h.now, fun c => (h.clean c).mark _⟩
  produced := by
    intro a m x md _ h hs _ _
    exact h.install (fun e he => h.before x (List.mem_of_find?_eq_some hs) e he)
  hostEnded := by
    intro a m v h
    refine ⟨h.consts, h.before, h.now, fun c e he => ?_⟩
    dsimp only at he
    split at he
    · rw [Array.toList_push] at he
      rcases List.mem_append.mp he with old | new
      · exact h.clean c e old
      · rw [List.mem_singleton.mp new]
        exact True.intro
    · exact h.clean c e he

/-- The start owes no step. -/
theorem pendingApart_start [Code C P] (c : C) : PendingApart (Machine.start c : Machine P) := by
  intro t ht
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
  subst ht
  intro _ he
  cases he

/-- The start accesses no place. -/
theorem spares_begin [Code C P] (c : C) : Spares (Machine.start c : Machine P) := by
  intro e he
  cases kind : e.kind with
  | access a => exact absurd kind (Machine.start_event_access he a)
  | _ => trivial

end ConstantsKept

open ConstantsKept in
/-- What each step keeps, an execution keeps. -/
theorem reaches_kept [Code C P] {c : C} {env : Env} {m n : Machine P} (path : Reaches c env m n) :
    PendingApart m → Kept m n := by
  induction path with
  | refl => exact Kept.refl
  | step u u' u'' src first _ ih =>
    intro h
    have k := (constantsWalk c env src.concerns).source (constantsHost src.concerns) (Kept.refl h) first
    have g := ih k.now
    exact ⟨k.consts.trans g.consts, h, g.now, fun c => g.clean (k.clean c)⟩

open ConstantsKept in
/-- Every machine an execution reaches holds what its start holds at every
named constant's root, and owes no step that touches one. -/
theorem reaches_keeps_constants [Code C P] {c : C} {env : Env} {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) :
    ConstsSame (Machine.start c : Machine P).store m.store ∧ PendingApart m :=
  have k := reaches_kept hr (pendingApart_start c)
  ⟨k.consts, k.now⟩

open ConstantsKept in
/-- No access an execution records writes a place under a named constant's
root. -/
theorem reaches_spares_constants [Code C P] {c : C} {env : Env} {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) {e : Event} (he : e ∈ m.trace.toList) {a : Access}
    (kind : e.kind = .access a) (writes : a.writes = true) (x : String) : a.place.root ≠ .constant x := by
  intro root
  have h := (reaches_kept hr (pendingApart_start c)).clean (spares_begin c) e he
  rw [kind] at h
  have no : a.place.root.isConstant = false := h writes
  rw [root] at no
  cases no

open ConstantsKept in
/-- A store with every named constant of one that holds the program's holds
them. -/
theorem constantsHeld_same {Ty : Type} {tc : TypeCells Ty} {prog : OwnProgram Ty} {s t : Store}
    (same : ConstsSame s t) (h : constantsHeld tc prog s = true) : constantsHeld tc prog t = true := by
  unfold constantsHeld at h ⊢
  simp only [List.all_eq_true] at h ⊢
  intro b hb ct hct
  obtain ⟨cn, ty⟩ := ct
  have hc : (match s.get? ⟨.constant cn, []⟩ with
      | some (.owned v) => fitsTy tc ty v
      | _ => false) = true := h b hb (cn, ty) hct
  have e : t.get? ⟨.constant cn, []⟩ = s.get? ⟨.constant cn, []⟩ := same cn
  show (match t.get? ⟨.constant cn, []⟩ with
      | some (.owned v) => fitsTy tc ty v
      | _ => false) = true
  rw [e]
  exact hc

/-- In a store that holds the program's named constants, a constant has the
shape of its declared type. -/
theorem constantsHeld_fit {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {frames : List (Frame P)} {s u : Store} {c : String} {t : Ty}
    (held : constantsHeld tc prog s = true) (type : stackRootTy prog nodeOf frames u (.constant c) = some t) :
    holdsFitExcept tc s t ⟨.constant c, []⟩ [] = true := by
  simp only [stackRootTy] at type
  obtain ⟨b, hb, hfind⟩ := List.exists_of_findSome?_eq_some type
  obtain ⟨ct, hct, eq⟩ := Option.map_eq_some_iff.mp hfind
  have mem := List.mem_of_find?_eq_some hct
  have name : ct.1 = c := by simpa using List.find?_some hct
  unfold constantsHeld at held
  have each := List.all_eq_true.mp (List.all_eq_true.mp held b hb) ct mem
  obtain ⟨cn, ty⟩ := ct
  simp only at name eq each
  subst name
  subst eq
  cases hg : s.get? ⟨.constant cn, []⟩ with
  | none => simp [hg] at each
  | some v =>
    cases v with
    | owned v =>
      simp only [hg] at each
      simpa [holdsFitExcept, exemptUnder, hg, fitsTyExcept, fitsTy] using each
    | ref _ => simp [hg] at each
    | range _ _ => simp [hg] at each

open ConstantsKept in
/-- The store an execution starts with holds the program's named constants
(`constantsHeld`), so every store the execution reaches does: no step changes
what a constant's root holds (`reaches_keeps_constants`). -/
theorem constantsHeld_reached {Ty : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {prog : OwnProgram Ty} {m : Machine P} (h : constantsHeld tc prog (Machine.start c : Machine P).store = true)
    (hr : Reaches c env (Machine.start c) m) : constantsHeld tc prog m.store = true :=
  constantsHeld_same (reaches_keeps_constants hr).1 h

/-! ## At a machine of a run -/

section
variable {Ty : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}

theorem SeqRun.At.constants (h : R.At m) : ConstantsKept.ConstsSame (Machine.start R.code : Machine P).store m.store := by
  refine (h.invariant (fun m => ConstantsKept.ConstsSame (Machine.start R.code : Machine P).store m.store ∧
    ConstantsKept.PendingApart m) ⟨fun _ => rfl, ConstantsKept.pendingApart_start R.code⟩ fun u v src here old goes => ?_).1
  have k : ConstantsKept.Kept u v := StepWalk.goes (ConstantsKept.constantsWalk R.code R.env src.concerns)
    (ConstantsKept.constantsHost src.concerns) (ConstantsKept.Kept.refl old.2) rfl rfl (here.steps goes)
    (fun _ _ k => k.keeps (ConstantsKept.Keeps.dropActivation _ _)) fun _ _ _ _ _ _ => (ConstantsKept.Kept.refl old.2).install fun _ mem => by cases mem
  exact ⟨old.1.trans k.consts, k.now⟩

theorem SeqRun.At.constantsHeld {tc : TypeCells Ty} {prog : OwnProgram Ty} (h : R.At m)
    (start : Kernel.constantsHeld tc prog (Machine.start R.code : Machine P).store = true) :
    Kernel.constantsHeld tc prog m.store = true :=
  constantsHeld_same h.constants start

end

end Kernel
