import Whitefoot.OwnProofs.CallSteps
import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.ExitActs
import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.RowDests
import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.RowFits
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.WaitingWrites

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
the entry copies, the argument temporaries and every reference variable are
such bindings.

`protectHeld` says that no place a structural entry of the frame above selects
is a proper ancestor of what a valid reference selects or covers a key set it
depends on (`Here.protects`). It
is asked of structural entries only, since a write at a primitive type has no
place below it and is at no key set. A key set the frame's own arguments were
passed with is kept by the condition its call began under (`entryKeysApart`,
`Here.key_kept`) [EFF-5, PRE-1]. A place the row's control writes later can have such a type:
that no valid reference selects a place inside it follows from the values the
store holds (`RowEdits.dest_above`, `Here.selects_no_dest`).
-/

namespace Kernel
namespace WaitingKept

open StoreEdits RowEdits WaitingWrites RowKept RowHeldFit StrandLocal

/-! ## Bindings with machine names -/

section Names
variable {Ty : Type} [DecidableEq Ty] {s t : Store} {b : Body Ty} {act : ActId}

/-- The stores agree on the entry copies and argument temporaries of `act`. -/
def SameMachine (s t : Store) (act : ActId) : Prop :=
  ∀ n, machineName n = true → t.root? (.binding act n) = s.root? (.binding act n)

private theorem SameMachine.at (h : SameMachine s t act) {n : String}
    (hn : (∃ y, n = entryName y) ∨ ∃ i, n = tempName "arg" i) :
    t.root? (.binding act n) = s.root? (.binding act n) := by
  rcases hn with ⟨y, rfl⟩ | ⟨i, rfl⟩
  · exact h _ (Creation.entry_machine y)
  · exact h _ (Creation.argument_machine i)

theorem rows_same (h : SameMachine s t act) : rowsApartHeld t b act = rowsApartHeld s b act := by
  simp only [rowsApartHeld]
  apply own_all_congr
  intro e _
  congr 1
  apply own_all_congr
  intro e' _
  congr 1
  apply own_all_congr
  rintro ⟨n1, n2⟩ hp
  have hp' := List.of_mem_zip hp
  have h1 := h.at (ConsumeKeeps.mem_roots_name hp'.1)
  have h2 := h.at (ConsumeKeeps.mem_roots_name hp'.2)
  simp only [h1, h2]

theorem writes_same (h : SameMachine s t act) : writeEntryPlaces t b act = writeEntryPlaces s b act := by
  unfold writeEntryPlaces
  congr 1
  funext e
  split
  · apply ConsumeKeeps.flatMap_congr_mem
    intro x hx
    show heldRowPlaces e.path (t.root? (.binding act x)) = heldRowPlaces e.path (s.root? (.binding act x))
    rw [h.at (ConsumeKeeps.mem_roots_name hx)]
  · rfl

omit [DecidableEq Ty] in
theorem unprepared_same (h : SameMachine s t act) (nd : (t.roots.map (·.1)).Nodup)
    (empty : noPreparedRefs s act = true) : noPreparedRefs t act = true := by
  unfold noPreparedRefs at empty ⊢
  apply List.all_eq_true.mpr
  rintro ⟨r, v⟩ mem
  cases r with
  | binding a n =>
    by_cases ha : a = act
    · subst ha
      cases arg : isArgName n with
      | false => simp [arg]
      | true =>
        have root := h n (Creation.arg_reserved arg)
        rw [Store.root?_of_mem nd mem] at root
        have old := List.all_eq_true.mp empty _ (ov_root?_mem root.symm)
        simpa [arg] using old
    · simp [ha]
  | _ => rfl

omit [DecidableEq Ty] in
theorem passed_same (h : SameMachine s t act) (nd : (t.roots.map (·.1)).Nodup)
    (outside : passedRefsOutside s act = true) : passedRefsOutside t act = true := by
  unfold passedRefsOutside at outside ⊢
  apply List.all_eq_true.mpr
  rintro ⟨r, v⟩ mem
  cases r with
  | binding a n =>
    by_cases ha : a = act
    · subst ha
      cases special : machineName n with
      | false =>
        obtain ⟨entry, arg⟩ := RowPrefixReferencesProof.name_not_special special
        simp [passedOutside, entry, arg]
      | true =>
        have root := h n special
        rw [Store.root?_of_mem nd mem] at root
        exact List.all_eq_true.mp outside _ (ov_root?_mem root.symm)
    · simp [passedOutside, ha]
  | _ => rfl

/-- Where no argument temporary holds a reference, each place the activation
may write is one an entry selects below its parameter's target. -/
theorem written_entry {q : Place} (empty : noPreparedRefs s act = true) (hq : q ∈ writeEntryPlaces s b act) :
    ∃ e ∈ b.row, e.cat = .writes ∧ q ∈ heldRowPlaces e.path (s.root? (.binding act (entryName e.path.param))) := by
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hq
  by_cases hw : e.cat = .writes
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at hm
    obtain ⟨n, hn, hp⟩ := List.mem_flatMap.mp hm
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨e, he, hw, hp⟩
    · exfalso
      obtain ⟨i, rfl⟩ : ∃ i, n = tempName "arg" i := by
        cases hf : b.params.findIdx? (·.1 == e.path.param) with
        | none => simp [hf] at hn
        | some i =>
          simp only [hf, Option.map_some, Option.toList_some, List.mem_singleton] at hn
          exact ⟨i, hn⟩
      cases hr : s.root? (.binding act (tempName "arg" i)) with
      | none => simp [hr] at hp
      | some v =>
        have ok := List.all_eq_true.mp empty _ (ov_root?_mem hr)
        rw [hr] at hp
        obtain ⟨z, hz, _⟩ := heldRowPlaces_target hp
        cases v with
        | owned o => simp [Held.targets] at hz
        | ref q => simp [Held.targets, Creation.argument_name] at ok
        | range o es => simp [Held.targets, Creation.argument_name] at ok
  · simp [hw] at hm

/-- A location rooted at a statement's state selects through a reference the
statement's binding holds. -/
theorem state_held {tc : TypeCells Ty} {val : Valuation} {l : Loc Ty} {ts : List Place} {base : Option Place}
    {x : String} {r : Root} (resolved : Joins.Resolved l) (holds : locHolds tc val s act l ts base = true)
    (root : l.root = .state x) (sel : ExitHistory.Selects ts base r) :
    ∃ q ks, s.root? (.binding act x) = some (.ref q ks) := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclose_prefix _ _ resolved encl
  rw [Joins.known_root, root] at atRoot
  have found : rootSel s act (.state x) ≠ none := by
    intro empty
    rw [empty] at atRoot
    rcases sel with ⟨q, hq, _⟩ | ⟨q, hq, _⟩
    · obtain ⟨p, hp, _⟩ := atRoot.1 q hq
      exact ov_mem_none hp
    · rcases atRoot.2 q hq with ⟨p, hp, _⟩ | ⟨es, eq⟩
      · exact ov_mem_none hp
      · cases eq
  simp only [rootSel] at found
  split at found
  · rename_i held
    exact ⟨_, _, held⟩
  · exact (found rfl).elim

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
    (same : SameMachine s t act) (nd : (t.roots.map (·.1)).Nodup)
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
  obtain ⟨⟨calls, empty⟩, view, viewParts⟩ := old
  refine ⟨⟨calls, unprepared_same same nd empty⟩, ?_⟩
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
        have same : RootKept.Same (.binding k.act x) m.store u := by
          refine BinderSet.row_keeps reach run res point body atNode ?_ ?_ ?_
          · obtain ⟨t, decl⟩ := Guards.binder_ref reach.1.2.2.2.1 hb hx
            intro s'
            simp only [Realized.rootTy, stackRootTy]
            cases hf : st.frames.find? (·.act == k.act) with
            | none => rfl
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
          · intro y eq e he p q begins
            exact quiet k hk (Root.binding.inj eq).1 y p q (begins ▸ he)
        have eq : u.root? (.binding k.act x) = m.store.root? (.binding k.act x) := same
        simp only [eq]
  | _ => rfl

/-- What the entries, or the structural ones, of a frame of the running strand
select only narrows at the strand's row. -/
theorem above_narrow {u : Store} {es : List RowEvent} {ctl : Control P} {above : Frame P} {fa ja : Nat}
    {b part : Body Ty} (of : CallScope.Part R.tc b part) (reach : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok u es ctl)
    (mem : above ∈ st.frames) (point : R.nodeOf above.point = some (fa, ja)) (body : R.prog[fa]? = some b) :
    WritesNarrow (writeEntryPlaces m.store part above.act) (writeEntryPlaces u part above.act) := by
  have strand : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have top : f ∈ st.frames := by
    obtain ⟨_, _, _, _, _, callers, stack⟩ := run
    rw [stack]
    exact List.mem_cons_self
  have rows := reached_rows reach
  have hb := List.mem_of_getElem? body
  have names := reached_names reach hb
  refine narrow_of_within of rows hb names ((within_writes of rows hb names).row of body reach run ?_ res)
  intro act
  rw [(ExitActs.frames_unique reach strand strand top mem act).2]
  exact ⟨ja, point⟩

/-- A frame still waits as it must after the strand's row, where the row
leaves its entry copies, its argument temporaries and what its valid
references hold as they were. -/
theorem waitsAt_kept {u : Store} {es : List RowEvent} {ctl : Control P} {g above : Frame P}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok u es ctl)
    (mem : above ∈ st.frames) (same : SameMachine m.store u g.act) (nd : (u.roots.map (·.1)).Nodup)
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
    have whole := above_narrow (R := R) .whole reach run res mem pointA body
    have parts := above_narrow (R := R) .structural reach run res mem pointA body
    exact waits_same w.body body (Realized.ins_of_stateAt w.body w.state) same nd (holders fn r b a w) whole parts held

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
        beq_iff_eq.mp held, ?_⟩
      split at decl
      · rename_i eq
        cases decl
        exact eq
      · cases decl

/-- A declared type the lower frames of a stack give a root is the one the
whole stack gives it. -/
theorem root_suffix (reach : R.Reached m) (mem : st ∈ m.strands) (suf : gs <:+ st.frames) {r : Root} {u : Ty}
    (h : R.rootTy gs m.store r = some u) : R.rootTy st.frames m.store r = some u := by
  obtain ⟨pre, eq⟩ := suf
  cases r with
  | binding a x =>
    simp only [Realized.rootTy, stackRootTy] at h ⊢
    cases hf : gs.find? (·.act == a) with
    | none => simp [hf] at h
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
      cases (StatementBindings.bindersTyped_reached reach).agree _ _ _ other bound
      rfl
  | constant c => exact h
  | frozen o => simp [Realized.rootTy, stackRootTy] at h
  | word o => simp [Realized.rootTy, stackRootTy] at h

/-- Of a place typed by the lower frames the whole stack gives the same type
of its root. -/
theorem suffix_root (reach : R.Reached m) (mem : st ∈ m.strands) (suf : gs <:+ st.frames) {tc : TypeCells Ty}
    {t : Ty} {q : Place} (typed : typedAt tc m.store (R.rootTy gs m.store) t q = true) :
    R.rootTy st.frames m.store q.root = R.rootTy gs m.store q.root := by
  by_cases const : ∃ c, q.root = .constant c
  · obtain ⟨c, root⟩ := const
    rw [root]
    rfl
  · obtain ⟨u, root, _⟩ := typed_parts (fun c root => const ⟨c, root⟩) typed
    rw [root]
    exact root_suffix reach mem suf root

omit [Code C P] in
theorem filled_root {tc : TypeCells Ty} {u : Store} {rt rt' : Root → Option Ty} {q : Place}
    (h : rt' q.root = rt q.root) : slotFilled tc u rt' q = slotFilled tc u rt q := by
  rcases EntryOccupancy.slot_cases (tc := tc) q with always | ⟨p, j, rfl⟩
  · rw [always, always]
  · exact EntryOccupancy.slotFilled_same (EntryOccupancy.storageAt_root (q := p) h) fun _ _ => rfl

end Types

/-! ## The edits of the row -/

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}
  {callers rest : List (Frame P)} {above g : Frame P} {fn r : Nat} {b : Body Ty} {a : AState Ty}
  {L : List Place} {q : Place}

/-- The widest limits the edits of the row respect. -/
def limits (d : RowContext C P Ty) : Limits where
  kept z := Outside d z.root ∧
    ((∀ p, RowEdits.Entry d p → (∀ c, p.root ≠ .constant c) → Protected p z) ∨
      Shaped d z ∧ ∀ p, RowEdits.Structural d p → (∀ c, p.root ≠ .constant c) → Protected p z)
  apart z := Outside d z.root ∧ ∀ p, RowEdits.Entry d p → (∀ c, p.root ≠ .constant c) → p.overlaps z = false
  under := rowHoles d.m.store d.b d.f.act []

theorem respects (d : RowContext C P Ty) : Respects d (limits d) where
  under _ h := h
  outside _ h := h.elim (·.1) (·.1)
  kept _ h := h.2
  apart _ h := h.2

theorem chain (d : RowContext C P Ty) : Chain (limits d) d.R.tc (startTy d) d.m.store d.store :=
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
def Left (d : RowContext C P Ty) (q : Place) : Prop :=
  (limits d).kept q ∧ (∃ t, typedAt d.R.tc d.m.store (startTy d) t q = true) ∧
    ((limits d).apart q ∨ ∀ v, d.store.get? q = some v → v.releaseWork = false)

theorem Left.typed (h : Left d q) : ∃ t, typedAt d.R.tc d.store (startTy d) t q = true := by
  obtain ⟨kept, ⟨t, typed⟩, _⟩ := h
  exact ⟨t, (chain d).typed kept typed⟩

/-- A reference to kept places of its type's shape still selects such places. -/
theorem sel_fits {act : ActId} {x : String} {t : Ty} {v : Held} (left : ∀ q ∈ L, Left d q)
    (root : d.m.store.root? (.binding act x) = some v)
    (typed : bindingTyped d.R.tc d.m.store (startTy d) act t x = true)
    (kept : ∀ q ∈ v.targets.getD [], (limits d).kept q)
    (fit : selFitsExcept d.R.tc d.m.store L t v.sel? = true) :
    selFitsExcept d.R.tc d.store (d.ctl.pendingDest ++ L) t v.sel? = true := by
  have holes : ∀ q ∈ L, ∃ t, typedAt d.R.tc d.store (startTy d) t q = true := fun q hq => (left q hq).typed
  simp only [bindingTyped, root] at typed
  cases v with
  | owned o => simp [Held.sel?, selFitsExcept] at fit
  | ref q =>
    exact kept_fit (respects d) (fun _ mem => mem) (kept q (by simp [Held.targets])) typed fit holes
  | range o es =>
    simp only [Held.sel?, selFitsExcept] at fit ⊢
    cases el : d.R.tc.rangeElem? t with
    | none => simp [el] at fit
    | some e =>
      simp only [el, List.all_eq_true] at fit ⊢
      simp only [EntriesTyped.elem_of_rangeElem el, List.all_eq_true] at typed
      exact fun q hq => kept_fit (respects d) (fun _ mem => mem) (kept q (by simpa [Held.targets] using hq))
        (typed q hq) (fit q hq) holes

/-- A kept place keeps its typed position under the types the row leaves. -/
theorem typed_end {t : Ty} (kept : (limits d).kept q) (state : ∀ o, q.root = .state o → d.node.beginsAtomic = false)
    (old : typedAt d.R.tc d.m.store (startTy d) t q = true) :
    typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t q = true := by
  have same : d.R.rootTy d.st.frames d.store q.root = startTy d q.root := by
    cases root : q.root with
    | state o => exact congrFun (RowShares.boundary_types d (state o root) d.finalBoundary) _
    | _ => exact RowShares.rootTy_off_state d.R d.st.frames d.m.store d.store (fun _ h => by cases h)
  rw [EntriesTyped.typedAt_root same]
  exact (chain d).typed kept old

theorem binding_typed {act : ActId} {x : String} {t : Ty}
    (same : d.store.root? (.binding act x) = d.m.store.root? (.binding act x))
    (kept : ∀ v, d.m.store.root? (.binding act x) = some v → ∀ q ∈ v.targets.getD [],
      (limits d).kept q ∧ ∀ o, q.root = .state o → d.node.beginsAtomic = false)
    (old : bindingTyped d.R.tc d.m.store (startTy d) act t x = true) :
    bindingTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) act t x = true := by
  unfold bindingTyped at old ⊢
  rw [same]
  cases root : d.m.store.root? (.binding act x) with
  | none => rfl
  | some v =>
    simp only [root] at old
    have each := kept v root
    cases v with
    | owned o => rfl
    | ref q =>
      obtain ⟨k, st⟩ := each q (by simp [Held.targets])
      exact typed_end k st old
    | range o es =>
      cases el : d.R.tc.elem t with
      | none => simp [el] at old
      | some e =>
        simp only [el, List.all_eq_true] at old ⊢
        intro q hq
        obtain ⟨k, st⟩ := each q (by simpa [Held.targets] using hq)
        exact typed_end k st (old q hq)

/-! ## A frame that waits below the running one -/

/-- Frame `g`, at node `r` of body `b` in state `a`, waits below the frame
`above`, and each place an entry of the running row covers is under one
`above` may write, or in a root the frames from `g` down do not name, and so
for the structural entries of the two. -/
structure Here (d : RowContext C P Ty) (callers : List (Frame P)) (above g : Frame P) (rest : List (Frame P))
    (fn r : Nat) (b : Body Ty) (a : AState Ty) : Prop where
  stack : d.st.frames = d.f :: callers
  suffix : (above :: g :: rest) <:+ d.st.frames
  waits : Waits d.R d.m g above fn r b a
  apart : ∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id above (g :: rest) p
  structural : ∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (parts d.R) above (g :: rest) p

namespace Here

variable (h : Here d callers above g rest fn r b a)
include h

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

theorem ref_dead {x : String} (ref : ReferenceNames.MayHoldRef b x) : x ∉ a.live := by
  rcases ref with ⟨t, decl⟩ | ⟨y, rfl⟩ | ⟨i, rfl⟩
  · intro live
    obtain ⟨u, own⟩ := h.live_own live
    rw [decl] at own
    cases own
  · exact h.machine_dead (Creation.entry_machine y)
  · exact h.machine_dead (Creation.argument_machine i)

/-- No edit of the row is in a binding of the frame that is not live. -/
theorem still {x : String} (dead : x ∉ a.live) : (limits d).still (.binding g.act x) := by
  refine .inl ⟨h.outside (Foot.own x), fun p entry _ => ov_overlaps_of_root fun same => ?_⟩
  have root : p.root = .binding g.act x := same
  rcases h.apart p entry with ⟨w, hw, cover⟩ | off
  · have live := (h.waits.allows w hw).2.1
    have eq : w.root = .binding g.act x := (ov_covers_iff.mp cover).1.symm.trans root
    simp only [liveHeld, eq, bne_self_eq_false, Bool.false_or] at live
    exact dead (List.contains_iff_mem.mp live)
  · exact off (by rw [root]; exact Foot.own x)

theorem same {x : String} (dead : x ∉ a.live) :
    d.store.root? (.binding g.act x) = d.m.store.root? (.binding g.act x) := (chain d).root (h.still dead)

theorem machine : SameMachine d.m.store d.store g.act := fun _ machine => h.same (h.machine_dead machine)

/-- No place a structural entry of the frame above selects is a proper
ancestor of a place a valid reference selects, or covers its range's base or
a key set it depends on. -/
theorem protects {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {v : Held}
    (root : d.m.store.root? (.binding g.act z.name) = some v) {w : Place}
    (hw : Writes d.R d.m (parts d.R) above w) :
    (∀ q ∈ v.targets.getD [], machineRel.properPrefix w q = false) ∧ (∀ o, v.base = some o → w.covers o = false) ∧
      ∀ y ∈ v.selectors, w.covers y = false := by
  have all := List.all_eq_true.mp (h.waits.structural w hw).2 v
    (List.mem_filterMap.mpr ⟨z, mem, by simp [valid, root]⟩)
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at all
  refine ⟨all.1.1, fun o base => by simpa [base] using all.1.2, fun y hy => ?_⟩
  refine Bool.eq_false_iff.mpr fun hit => ?_
  have some_ := List.any_eq_true.mpr ⟨y, hy, hit⟩
  rw [all.2] at some_
  cases some_

/-- The target a parameter the function's row reaches was passed is kept. -/
theorem entry_kept (apart : rowsApartHeld d.m.store b g.act = true) (wf : heldWellFormed d.m.store g.act = true)
    {x : String} (row : b.inRow x = true) {v : Held}
    (root : d.m.store.root? (.binding g.act (entryName x)) = some v) {z : Place} (hz : z ∈ v.targets.getD []) :
    (limits d).kept z := by
  obtain ⟨ts, ht, mem⟩ : ∃ ts, v.targets = some ts ∧ z ∈ ts := by
    cases ht : v.targets with
    | none => simp [ht] at hz
    | some ts => exact ⟨ts, rfl, by simpa [ht] using hz⟩
  have foot := entry_foot d.reached d.running h.suf root ht mem
  refine ⟨h.outside foot, .inl fun p entry nc => ?_⟩
  by_cases same : p.root = z.root
  · rcases h.apart p entry with ⟨w, hw, cover⟩ | off
    · have wroot : w.root = z.root := (ov_covers_iff.mp cover).1.symm.trans same
      have cov := (h.waits.allows w hw).1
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
          obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt d.reached _ v ts root ht
          obtain ⟨u, hu, opened⟩ := named_open d.reached d.running h.suf (o := o)
            (.inl ⟨x, k, ts, v.support, last, .inl (.inl ⟨z, mem, wroot.symm.trans hr⟩)⟩)
          exact (List.pairwise_cons.mp h.order.opened).1 u hu
            ⟨fn, r, b, y, h.waits.point, h.waits.body, label⟩ opened
        | constant c => simp [hr] at own
        | frozen o => rw [← wroot, hr] at foot; exact foot
        | word o => rw [← wroot, hr] at foot; exact foot
      · obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp covered
        obtain ⟨e, he, writes, selected⟩ := written_entry h.waits.unprepared hq
        exact EntriesTyped.entry_protected apart wf row root hz he writes selected (ov_covers_trans hc cover)
    · exact (off (by rw [same]; exact foot)).elim
  · exact EntriesTyped.protect_apart same

/-- What a valid reference of the frame selects is kept, and so are the slots
of its range's base. -/
theorem holder_kept {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {w : RowSelection Ty}
    (known : w.Known d.R.tc (d.R.val d.m g) g.act d.m.store (startTy d) b z) :
    (∀ q ∈ w.targets, (limits d).kept q) ∧ ∀ q ∈ w.held.base, (limits d).kept (q.below [Layout.slots]) := by
  obtain ⟨root, targets, _, _, qualified, _⟩ := known
  obtain ⟨types, base⟩ := RowEditAccess.targets_typed targets qualified
  have foot : ∀ x, ExitHistory.Selects w.targets w.held.base x → Foot d.R (g :: rest) x := fun x sel =>
    holder_foot d.reached d.running h.suf h.waits.point h.waits.body h.waits.state mem valid root targets (.inl sel)
  constructor
  · intro q hq
    have named := foot q.root (.inl ⟨q, hq, rfl⟩)
    refine ⟨h.outside named, .inr ⟨.inl (types q hq), fun p entry _ x cover lt hit => ?_⟩⟩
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
    refine ⟨h.outside named, .inr ⟨.inr (.inl ⟨q, t, rfl, storage⟩), fun p entry _ x cover lt hit => ?_⟩⟩
    have over : x.covers q = true := by
      rcases EntryOccupancy.cover_one cover with over | eq
      · exact over
      · rw [eq] at lt
        exact (Nat.lt_irrefl _ lt).elim
    rcases h.structural p entry with ⟨o, ho, top⟩ | off
    · have no := (h.protects mem valid root ho).2.1 q hq
      rw [ov_covers_trans top (ov_covers_trans hit over)] at no
      cases no
    · exact off (by rw [← (ov_covers_iff.mp (ov_covers_trans hit over)).1]; exact named)

/-- Each key set a valid reference of the frame depends on is kept [PRE-1]. One
its own arguments were passed with is apart from what the frame may write; one
a dependency of the variable selects has a key set's type, and no place the
frame above writes structurally covers it. -/
theorem key_kept {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {v : Held} {ts : List Place}
    (root : d.m.store.root? (.binding g.act z.name) = some v) (ht : v.targets = some ts) {G : TargetMap}
    (share : frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a) {y : Place}
    (hy : y ∈ v.selectors) : (limits d).kept (y.below [Layout.slots]) := by
  obtain ⟨_, keys, passed⟩ := share
  have foot : Foot d.R (g :: rest) y.root :=
    holder_foot d.reached d.running h.suf h.waits.point h.waits.body h.waits.state mem valid root ht (.inr ⟨y, hy, rfl⟩)
  have out : Outside d (y.below [Layout.slots]).root := h.outside foot
  have above : ∀ x : Place, x.covers (y.below [Layout.slots]) = true →
      x.path.length < (y.below [Layout.slots]).path.length → x.covers y = true := by
    intro x cover lt
    rcases EntryOccupancy.cover_one cover with over | eq
    · exact over
    · rw [eq] at lt
      exact (Nat.lt_irrefl _ lt).elim
  rcases keys z mem valid v root y hy with entry | ⟨dep, _, _, val, _, reads⟩
  · obtain ⟨away, clear⟩ := passed y entry
    refine ⟨out, .inl fun p covered _ x cover lt hit => ?_⟩
    have top := ov_covers_trans hit (above x cover lt)
    rcases h.apart p covered with ⟨w, hw, over⟩ | off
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
        | frozen o => rw [wroot, hr] at foot; exact foot
        | word o => rw [wroot, hr] at foot; exact foot
      · obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp under
        obtain ⟨e, he, writes, selected⟩ := written_entry h.waits.unprepared hq
        have no := clear e he writes q selected
        rw [ov_covers_trans hc wy] at no
        cases no
    · exact off (by rw [← (ov_covers_iff.mp top).1]; exact foot)
  · obtain ⟨t, typed, key⟩ := RowKeyEdits.reads_typed (KeySets.reads_iff.mp reads)
    refine ⟨out, .inr ⟨.inr (.inr ⟨y, t, rfl, typed, key⟩), fun p entry _ x cover lt hit => ?_⟩⟩
    have top := ov_covers_trans hit (above x cover lt)
    rcases h.structural p entry with ⟨o, ho, over⟩ | off
    · have no := (h.protects mem valid root ho).2.2 y hy
      rw [ov_covers_trans over top] at no
      cases no
    · exact off (by rw [← (ov_covers_iff.mp top).1]; exact foot)

/-- A binding declared for a value has its declared type on the stack. -/
theorem own_type {x : String} {t : Ty} (decl : b.decl? x = some (t, .own)) :
    startTy d (.binding g.act x) = some t := by
  refine root_suffix d.reached h.strand h.suf ?_
  simp [Realized.rootTy, stackRootTy, h.waits.point, h.waits.body, decl]

theorem own_typed {x : String} {t : Ty} (decl : b.decl? x = some (t, .own)) (s : Store) :
    typedAt d.R.tc s (startTy d) t (Place.binding g.act x) = true := by
  simp [typedAt, Place.binding, h.own_type decl, typeUnder, Place.covers]

/-- A place the frame above saves for its return is left ready. -/
theorem dest_left (hq : q ∈ above.dests) {t : Ty}
    (typed : typedAt d.R.tc d.m.store (d.R.rootTy (g :: rest) d.m.store) t q = true) : Left d q := by
  have foot := dest_foot d.reached d.running h.suffix hq typed
  have out := h.outside foot
  have typed' : typedAt d.R.tc d.m.store (startTy d) t q = true := by
    rw [EntriesTyped.typedAt_root (suffix_root d.reached h.strand h.suf typed)]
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
    obtain ⟨p, ⟨e, he, _, z, selected, cover⟩, nc, over⟩ := hit
    have proot : p.root = (Place.binding g.act x).root := by
      by_cases same : p.root = (Place.binding g.act x).root
      · exact same
      · rw [ov_overlaps_of_root same] at over
        cases over
    obtain ⟨o, mem, rfl, _⟩ := entry_hole d he selected []
    have oroot : o.root = .binding g.act x :=
      (ov_covers_iff.mp (ov_covers_trans (ov_covers_below o _) cover)).1.symm.trans proot
    obtain ⟨t', fit, typedO⟩ := entry_end d mem
    have addressO := CallFill.address_of_typed (fun c eq => by rw [oroot] at eq; cases eq) typedO
    have addressQ := CallFill.address_of_typed (fun c eq => by cases eq) (h.own_typed decl d.store)
    have same : o = Place.binding g.act x := by
      have no := RowEditAccess.primitive_no_proper prim addressQ addressO
      obtain ⟨root, path⟩ := o
      have oroot : root = .binding g.act x := oroot
      subst oroot
      cases path with
      | nil => rfl
      | cons i l =>
        rw [RowEditClass.proper_of_prefix (a := Place.binding g.act x) (q := ⟨.binding g.act x, i :: l⟩) rfl
          (Nat.zero_lt_succ _) List.nil_prefix] at no
        cases no
    rw [same] at addressO fit
    obtain rfl := Option.some.inj (addressO.symm.trans addressQ)
    have law := lawful d.toRowRun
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
        rcases RowOwners.dest_holds d hl with ⟨y, own⟩ | empty | ⟨u', prim', shape⟩
        · exact (out.own y (congrArg Place.root own)).elim
        · rw [empty] at value
          cases value
        · exact RowOwners.primitive_quiet law prim' (shape v value)
  · left
    refine ⟨out, fun p entry nc => ?_⟩
    cases over : p.overlaps (Place.binding g.act x) with
    | false => rfl
    | true => exact (hit ⟨p, entry, nc, over⟩).elim

/-- A valid reference is held by a binding that is not live. -/
theorem holder_dead (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a = true)
    {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) : z.name ∉ a.live := by
  obtain ⟨G, share⟩ := share
  obtain ⟨w, known, _⟩ := RowShares.witness_of_shared share mem valid
  obtain ⟨t, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
  exact h.ref_dead (.inl ⟨t, decl⟩)

/-! ### What the frame holds -/

/-- Where the frame holds a reference into a state, the row begins no
statement. -/
theorem outside_state (begins : d.node.beginsAtomic = true) : b.refsOutsideState g.act a d.m.store = true := by
  have sources := d.toRowRun.atomic_sources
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
  simp only [param, root, Option.all_some, Bool.and_eq_true] at one
  have no : false = true := Held.allStates_at one.1 (.inl hq) state
  cases no

theorem holder_no_begin {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {v : Held}
    (root : d.m.store.root? (.binding g.act z.name) = some v) (hq : q ∈ v.targets.getD []) {o : ObjId}
    (state : q.root = .state o) : d.node.beginsAtomic = false := by
  refine Bool.eq_false_iff.mpr fun begins => ?_
  have all := (Bool.and_eq_true_iff.mp (h.outside_state begins)).2
  have one := List.all_eq_true.mp all z mem
  simp only [valid, Option.isSome_none, Bool.false_or, root, Option.all_some] at one
  have no : false = true := Held.allStates_at one (.inl hq) state
  cases no

/-- The live bindings, entry targets and argument temporaries keep their shapes. -/
theorem fits (left : ∀ q ∈ L, Left d q) (apart : rowsApartHeld d.m.store b g.act = true)
    (wf : heldWellFormed d.m.store g.act = true)
    (entries : entriesTyped d.R.tc d.m.store (startTy d) b g.act = true)
    (old : fitsIn d.R.tc d.m.store b g.act L a = true) :
    fitsIn d.R.tc d.store b g.act (d.ctl.pendingDest ++ L) a = true := by
  have holes : ∀ q ∈ L, ∃ t, typedAt d.R.tc d.store (startTy d) t q = true := fun q hq => (left q hq).typed
  simp only [fitsIn, Bool.and_eq_true] at old ⊢
  obtain ⟨⟨live, passed⟩, temps⟩ := old
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun x hx => ?_
    have was := List.all_eq_true.mp live x hx
    obtain ⟨t, decl⟩ := h.live_own hx
    simp only [decl] at was ⊢
    exact kept_fit (respects d) (fun _ mem => mem) (whole_kept (h.outside (Foot.own x)))
      (h.own_typed decl d.m.store) was holes
  · refine List.all_eq_true.mpr ?_
    rintro ⟨x, t, mode⟩ mem
    have was := List.all_eq_true.mp passed _ mem
    cases mode with
    | own => rfl
    | ref =>
      cases row : b.inRow x with
      | false => simp [row]
      | true =>
        have sel : ∀ s : Store, rootSel s g.act (.refParam x) =
            (s.root? (.binding g.act (entryName x))).bind Held.sel? := by
          intro s
          simp only [rootSel]
          cases s.root? (.binding g.act (entryName x)) with
          | none => rfl
          | some v => cases v <;> rfl
        simp only [row, Bool.not_true, Bool.or_false, sel] at was ⊢
        rw [h.machine _ (Creation.entry_machine x)]
        cases root : d.m.store.root? (.binding g.act (entryName x)) with
        | none => simp [root, selFitsExcept] at was
        | some v =>
          rw [root, Option.bind_some] at was
          rw [Option.bind_some]
          have was : selFitsExcept d.R.tc d.m.store L t v.sel? = true := by simpa using was
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
          have one := List.all_eq_true.mp entries k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hk).1)
          simp only [hk, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at one
          rw [sel_fits left root one.1 (fun q hq => h.entry_kept apart wf row root hq) was, Bool.or_true]
  · refine List.all_eq_true.mpr fun x hx => ?_
    obtain ⟨n, rfl, present⟩ := (SameOn.mem_activationRoots _ _ _).mp hx
    cases arg : isArgName n with
    | false => simp [arg]
    | true =>
      have same := h.machine n (Creation.arg_reserved arg)
      rw [same] at present
      have was := List.all_eq_true.mp temps _ ((SameOn.mem_activationRoots _ _ _).mpr ⟨n, rfl, present⟩)
      obtain ⟨v, root⟩ := Option.isSome_iff_exists.mp present
      cases found : (List.range b.params.length).find? (tempName "arg" · == n) with
      | none => simp [arg, found, root] at was
      | some i =>
        have name : tempName "arg" i = n := by simpa using List.find?_some found
        cases v with
        | owned v =>
          cases param : b.params[i]? with
          | none => simp [arg, found, root, param] at was
          | some pr =>
            obtain ⟨x, t, mode⟩ := pr
            cases mode with
            | ref => simp [arg, found, root, param] at was
            | own =>
              have value : holdsFitExcept d.R.tc d.m.store t (Place.binding g.act n) L = true := by
                simpa [arg, found, root, param] using was
              have value' : holdsFitExcept d.R.tc d.store t (Place.binding g.act n) L = true := by
                have get : d.store.get? (Place.binding g.act n) = d.m.store.get? (Place.binding g.act n) := by
                  simp only [Store.get?, Place.binding, same]
                unfold holdsFitExcept at value ⊢
                rw [get]
                exact value
              simpa [arg, found, same, root, param] using
                holdsFit_mono (L' := d.ctl.pendingDest ++ L) (fun _ mem => List.mem_append_right _ mem) value'
        | ref q =>
          have ok := List.all_eq_true.mp h.waits.unprepared _ (ov_root?_mem root)
          simp [Held.targets, arg] at ok
        | range o es =>
          have ok := List.all_eq_true.mp h.waits.unprepared _ (ov_root?_mem root)
          simp [Held.targets, arg] at ok

/-- Only live bindings and argument temporaries hold release work, and no
place written later does. -/
theorem owners (left : ∀ q ∈ L, Left d q) (old : ownersLive d.m.store b g.act L [] a = true) :
    ownersLive d.store b g.act (d.ctl.pendingDest ++ L) [] a = true := by
  refine RowOwners.owners_of ?_ ?_
  · intro x v root work
    by_cases live : x ∈ a.live
    · obtain ⟨t, decl⟩ := h.live_own live
      exact .inl ⟨t, decl, live⟩
    · rw [h.same live] at root
      exact RowOwners.seed_cases old root work
  · intro q hq x root v value
    have out : ∀ y, q ≠ Place.binding d.f.act y := fun y eq =>
      (h.outside (Foot.own (R := d.R) (rest := rest) x)).own y (root.symm.trans (congrArg Place.root eq))
    rcases List.mem_append.mp hq with pending | hole
    · cases v with
      | ref | range => rfl
      | owned v =>
        rcases RowOwners.dest_holds d pending with ⟨y, own⟩ | empty | ⟨u, prim, shape⟩
        · exact (out y own).elim
        · rw [empty] at value
          cases value
        · exact RowOwners.primitive_quiet (lawful d.toRowRun) prim (shape v value)
    · rcases (left q hole).2.2 with apart | quiet
      · rw [(chain d).value apart] at value
        have was := List.all_eq_true.mp (Bool.and_eq_true_iff.mp old).2 q hole
        simpa [root, value] using was
      · exact quiet v value

theorem references (apart : rowsApartHeld d.m.store b g.act = true) (wf : heldWellFormed d.m.store g.act = true)
    {G : TargetMap} (share : targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a = true)
    (old : refsTyped d.R.tc d.m.store (startTy d) b g.act a = true)
    (nd : (d.store.roots.map (·.1)).Nodup) :
    refsTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) b g.act a = true := by
  simp only [refsTyped, Bool.and_eq_true] at old ⊢
  refine ⟨List.all_eq_true.mpr fun k hk => ?_, List.all_eq_true.mpr fun z mem => ?_⟩
  · have was := List.all_eq_true.mp old.1 k hk
    cases param : b.params[k]? with
    | none => rfl
    | some pr =>
      obtain ⟨x, t, mode⟩ := pr
      cases mode with
      | own => rfl
      | ref =>
        have temp := EntriesTyped.temp_unprepared (tc := d.R.tc) (rt := d.R.rootTy d.st.frames d.store) (t := t)
          (k := k) (unprepared_same h.machine nd h.waits.unprepared)
        cases row : b.inRow x with
        | false => simp [row, temp]
        | true =>
          simp only [param, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at was ⊢
          exact ⟨binding_typed (h.machine _ (Creation.entry_machine x)) (fun v root q hq =>
            ⟨h.entry_kept apart wf row root hq, fun o state => h.entry_no_begin param root hq state⟩) was.1, temp⟩
  · have was := List.all_eq_true.mp old.2 z mem
    cases valid : z.invalid with
    | some i => rfl
    | none =>
      simp only [valid, Option.isSome_none, Bool.false_or] at was ⊢
      obtain ⟨w, known, _⟩ := RowShares.witness_of_shared share mem valid
      obtain ⟨t, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
      unfold holderTyped at was ⊢
      simp only [decl] at was ⊢
      refine binding_typed (h.same (h.ref_dead (.inl ⟨t, decl⟩))) (fun v root q hq => ?_) was
      obtain rfl := Option.some.inj (known.1.symm.trans root)
      exact ⟨(h.holder_kept mem valid known).1 q (by simpa [known.2.1] using hq),
        fun o state => h.holder_no_begin mem valid root hq state⟩

/-- The frame agrees with its state after the row, but at the places written
later. -/
theorem agrees (left : ∀ q ∈ L, Left d q)
    (share : ∃ G, frameShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a)
    (nd : (d.store.roots.map (·.1)).Nodup)
    (old : frameAgrees d.R.tc (d.R.val d.m g) d.m.store d.m.trace (startTy d) b g.act L [] a = true) :
    frameAgrees d.R.tc (d.R.val d.m g) d.store (d.m.afterRow d.strand d.store d.events).trace
      (d.R.rootTy d.st.frames d.store) b g.act (d.ctl.pendingDest ++ L) [] a = true := by
  obtain ⟨G, full⟩ := share
  have share := full.1
  have holder := fun (z : Holder Ty) (mem : z ∈ a.holders) (valid : z.invalid = none) =>
    holder_of_frameAgrees old mem valid
  unfold frameAgrees at old ⊢
  simp only [Bool.and_eq_true] at old ⊢
  obtain ⟨⟨⟨fit, own⟩, ⟨rows, typed⟩, wf⟩, _⟩ := old
  have typedParts := typed
  simp only [refsTyped, Bool.and_eq_true] at typedParts
  have wf' : heldWellFormed d.store g.act = true := by
    have parts := Bool.and_eq_true_iff.mp wf
    exact Bool.and_eq_true_iff.mpr ⟨passed_same h.machine nd parts.1,
      (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).2⟩
  refine ⟨⟨⟨h.fits left rows wf typedParts.1 fit, h.owners left own⟩,
    ⟨by rw [rows_same h.machine]; exact rows, h.references rows wf share typed nd⟩, wf'⟩, ?_⟩
  refine List.all_eq_true.mpr fun z mem => ?_
  cases valid : z.invalid with
  | some i => rfl
  | none =>
    obtain ⟨v, ts, root, targets, _, exist, ref, fits⟩ := holder z mem valid
    obtain ⟨w, known, _⟩ := RowShares.witness_of_shared share mem valid
    obtain rfl := Option.some.inj (known.1.symm.trans root)
    obtain rfl := Option.some.inj (known.2.1.symm.trans targets)
    obtain ⟨keptTargets, keptBase⟩ := h.holder_kept mem valid known
    obtain ⟨t, decl⟩ := RowEditClass.qualified_ref known.2.2.2.2.1
    have still := h.still (h.ref_dead (.inl ⟨t, decl⟩))
    have good : ∀ l ∈ z.targets, Joins.Resolved l := by
      obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 h.waits.body
      have ins := Realized.ins_of_stateAt h.waits.body h.waits.state
      rw [(pass.atNode h.waits.inside).before] at ins
      have here := (pass.goodAt h.waits.inside).1
      rw [Option.some.inj (Option.some.inj ins)] at here
      exact fun l hl => (here.holders.paths z mem l hl).known
    have resolved := good w.loc known.2.2.1
    have known' : w.Known d.R.tc (d.R.val d.m g) g.act d.store (startTy d) b z := by
      refine (chain d).known (lawful d.toRowRun) (fun bad => resolved _ bad rfl) ?_ keptTargets keptBase known
      intro n hn
      cases lr : w.loc.root with
      | binding x =>
        simp only [lr, readThrough, List.mem_singleton] at hn
        rw [hn]
        exact still
      | constant c =>
        simp only [lr, readThrough, List.mem_singleton] at hn
        rw [hn]
        exact still
      | refParam x =>
        simp only [lr, readThrough, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact still
        · exact h.still (h.machine_dead (Creation.entry_machine x))
      | state x =>
        simp only [lr, readThrough, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact still
        · obtain ⟨_, sel⟩ := ReferenceNames.selects_some known.2.1
          obtain ⟨q, _, held⟩ := state_held resolved known.2.2.2.1 lr sel
          exact h.still (h.ref_dead (reference_name d.reached d.running h.suf h.waits.point h.waits.body
            (ts := [q]) held rfl))
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt d.reached _ _ _ root targets
    have typedZ : bindingTyped d.R.tc d.m.store (startTy d) g.act t z.name = true := by
      have was := List.all_eq_true.mp typedParts.2 z mem
      simpa [valid, holderTyped, decl] using was
    have both : selFitsExcept d.R.tc d.m.store L t w.held.sel? = true ∧
        selectorRootsLive d.m.store w.held = true := by simpa [heldFits, decl] using fits
    have fits' : selFitsExcept d.R.tc d.store (d.ctl.pendingDest ++ L) t w.held.sel? = true :=
      sel_fits left root typedZ (fun q hq => keptTargets q (by simpa [targets] using hq)) both.1
    have live : selectorRootsLive d.store w.held = true := List.all_eq_true.mpr fun y hy =>
      (chain d).sameHead (h.key_kept mem valid root targets full hy) (ov_covers_below y _) below_lt
        (Q := fun x => selectorBacked x = true) (fun same old => same.backed_eq.trans old)
        (List.all_eq_true.mp both.2 y hy)
    simp only [Option.isSome_none, Bool.false_or, known'.1, targets, Bool.and_eq_true]
    refine ⟨⟨⟨List.any_eq_true.mpr ⟨w.loc, known.2.2.1, known'.2.2.2.1⟩, ?_⟩, ?_⟩, ?_⟩
    · exact List.all_eq_true.mpr fun q hq => (chain d).existsAt (keptTargets q hq) (List.all_eq_true.mp exist q hq)
    · exact row_valid (respects d) still keptTargets keptBase
        (fun _ hy => h.key_kept mem valid root targets full hy) last ref
    · simp only [heldFits, decl, referentHoles]
      exact Bool.and_eq_true_iff.mpr ⟨fits', live⟩

/-! ### The places written later -/

/-- No valid reference of the frame selects a place strictly inside one the
row's control writes later. -/
theorem selects_no_dest {z : Holder Ty} (mem : z ∈ a.holders) (valid : z.invalid = none) {w : RowSelection Ty}
    (known : w.Known d.R.tc (d.R.val d.m g) g.act d.m.store (startTy d) b z) (hq : q ∈ d.ctl.pendingDest) :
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
    obtain ⟨T, address⟩ := types x hx
    exact dest_above (respects d) hq (outside x cover (.inl ⟨x, hx, rfl⟩)) (keptTargets x hx) cover lt address cover
      (.inr lt)
  | range o es =>
    have ho : o ∈ w.held.base := by
      rw [held]
      rfl
    rw [held] at inside
    have cover : q.covers o = true := inside
    obtain ⟨T, storage⟩ := base o ho
    obtain ⟨address, plain, _⟩ := RowEdit.storage_facts storage
    exact dest_above (respects d) hq (outside o cover (.inr ⟨o, ho, rfl⟩)) (keptBase o ho)
      (ov_covers_trans cover (ov_covers_below o _))
      (Nat.lt_of_le_of_lt (ov_covers_iff.mp cover).2.length_le below_lt) address cover (.inl plain)

/-- A place the frame above saves for its return is still ready for it. -/
theorem position (hq : q ∈ above.dests) {t : Ty}
    (old : pendingPosition d.R.tc d.m.store (d.R.rootTy (g :: rest) d.m.store) t q = true) :
    pendingPosition d.R.tc d.store (d.R.rootTy (g :: rest) d.store) t q = true := by
  obtain ⟨typed, filled⟩ := Bool.and_eq_true_iff.mp old
  have kept := (h.dest_left hq typed).1
  have root := suffix_root d.reached h.strand h.suf typed
  rw [types_kept d.reached d.running d.result d.point d.body d.atNode (fun k hk => h.suf.subset hk)
    fun k hk act => ((h.outside (Foot.mono (xs := [k]) (fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hk) (Foot.own ""))).own "" (by rw [act])).elim]
  refine Bool.and_eq_true_iff.mpr ⟨(chain d).typed kept typed, ?_⟩
  rw [← filled_root root, (chain d).filled kept, filled_root root]
  exact filled

/-- The frame still protects its references and return places for the frames
above it. -/
theorem pending {holes : List Place}
    (share : ∃ G, targetsShared d.R.tc (d.R.val d.m g) d.m.store (startTy d) b g.act G a = true)
    (old : d.R.PendingHeld d.m g rest (holes ++ above.dests) above) :
    (d.R.valuedAt d.m).PendingHeld (d.m.afterRow d.strand d.store d.events) g rest
      (d.ctl.pendingDest ++ holes ++ above.dests) above := by
  obtain ⟨inner, ready⟩ := old
  constructor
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
      obtain ⟨w, known, _⟩ := RowShares.witness_of_shared shared mem valid
      obtain rfl := Option.some.inj (known.1.symm.trans root)
      rw [h.selects_no_dest mem valid known later]
      rfl
    · exact List.all_eq_true.mp (all z mem valid v root) q hole
  · intro q hq
    obtain ⟨fa, ja, ba, t, point, body, result, position⟩ := ready q hq
    refine ⟨fa, ja, ba, t, point, body, result, ?_⟩
    rw [Machine.afterRow_store]
    exact h.position hq position

end Here

end WaitingKept
end Kernel
