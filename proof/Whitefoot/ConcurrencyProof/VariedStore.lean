module

public import Whitefoot.ConcurrencyProof.FrameReads
public import Whitefoot.ConcurrencyProof.Guards
public import Whitefoot.ConcurrencyProof.MoreHandles

/-! # Two stores apart from some bindings

[PAR-4] asks what a member's run makes of the copies of the cells it
accumulates whatever they start from. The runs compared are of one program from
two stores that differ only at some whole bindings: the cells, or a member's
copies of them, and the place a write of one keeps the value it displaced in.

`Alike mask V ks ls s t` says that the stores `s` and `t` are one store but for the
bindings `V`, where `s` holds `ks` and `t` holds `ls`. The mask omits roots from
the order comparison alone. The cell comparison omits all roots there. The
temporary comparison omits cells so it can recover the order of a returning
activation's bindings even when the caller's copies differ. Every operation on a
store that names no root of `V` gives the same from both and keeps the two
lists; one that ends an activation asks that `V` has no binding of it.

`Goes a m` says that a machine a step builds keeps the trace so far, which is
how an operation inside a step is known to touch no root of `V` where the
step's events do not (`Quiet`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

@[expose] public section


namespace Kernel
namespace Varied

variable {mask : Root → Bool}

open MoreHandles FrameStep

variable {C P : Type} {V : Root → Bool} {ks ls : List (Root × Held)} {s s' t t' : Store}

/-- `V` has no binding of an activation. -/
def Away (V : Root → Bool) (act : ActId) : Prop := ∀ n, V (.binding act n) = false

theorem setRoot_varied {r : Root} (s : Store) (h : V r = true) (w : Option Held) :
    (s.setRoot r w).without V = s.without V := by
  have rest : (s.roots.filter (·.1 != r)).filter (fun x => !V x.1) = s.roots.filter fun x => !V x.1 := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases e : x.1 = r
    · rw [e, h]
      rfl
    · simp [e]
  cases w with
  | none => exact congrArg (fun l => ({ s with roots := l } : Store)) rest
  | some w =>
    refine congrArg (fun l => ({ s with roots := l } : Store)) ?_
    show ((r, w) :: s.roots.filter (·.1 != r)).filter (fun x => !V x.1) = _
    rw [List.filter_cons_of_neg (by simp [h])]
    exact rest

/-- Order after omitting the roots whose presence or position can differ
at launch. For runs with temporaries these are the cells. -/
def order (mask : Root → Bool) (s : Store) : List Root := (s.without mask).roots.map (·.1)

theorem order_setRoot (s : Store) (r : Root) (w : Option Held) :
    order mask (s.setRoot r w) = if mask r then order mask s else
      (if w.isSome then [r] else []) ++ (order mask s).filter (· != r) := by
  unfold order
  cases e : mask r with
  | true => simp only [setRoot_varied s e, ↓reduceIte]
  | false =>
    rw [← setRoot_without s e]
    cases w <;> simp [Store.setRoot, List.filter_map, Function.comp_def]

theorem order_put {p : Place} {w : Option Held} (h : order mask t = order mask s) (left : s.put p w = some s')
    (right : t.put p w = some t') : order mask t' = order mask s' := by
  have kind : ∀ {u u' : Store}, u.put p w = some u' →
      ∃ v, u' = u.setRoot p.root v ∧ v.isSome = (!p.path.isEmpty || w.isSome) := by
    intro u u' put
    unfold Store.put at put
    cases e : p.path with
    | nil =>
      rw [e] at put
      cases put
      exact ⟨w, rfl, by simp⟩
    | cons i is =>
      rw [e] at put
      dsimp only at put
      split at put
      all_goals first
        | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp put
           exact ⟨_, rfl, rfl⟩)
        | cases put
  obtain ⟨v, rfl, some_⟩ := kind left
  obtain ⟨v', rfl, some'⟩ := kind right
  rw [order_setRoot, order_setRoot, h, some_, some']

theorem order_drop (s : Store) (act : ActId) :
    order mask (s.dropActivation act) = (order mask s).filter fun
      | .binding a _ => a != act
      | _ => true := by
  unfold order
  rw [← drop_without]
  unfold Store.dropActivation
  rw [List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun x _ => ?_)
  obtain ⟨r, v⟩ := x
  cases r <;> rfl

/-- Two stores agree outside `V`, where they hold `ks` and `ls`. Their lists of
roots agree after omitting `mask`. -/
structure Alike (mask V : Root → Bool) (ks ls : List (Root × Held)) (s t : Store) : Prop where
  same : s.without V = t.without V
  left : goneRoots V s = ks
  right : goneRoots V t = ls
  ordered : order mask t = order mask s

namespace Alike

theorem acts (h : Alike mask V ks ls s t) : t.acts = s.acts := (congrArg Store.acts h.same).symm

theorem root (h : Alike mask V ks ls s t) {r : Root} (free : V r = false) : t.root? r = s.root? r := by
  rw [← root?_without t free, ← h.same, root?_without s free]

theorem get (h : Alike mask V ks ls s t) {p : Place} (free : V p.root = false) : t.get? p = s.get? p := by
  rw [← get?_without t free, ← h.same, get?_without s free]

theorem exist (h : Alike mask V ks ls s t) {p : Place} (free : V p.root = false) : t.placeExists p = s.placeExists p := by
  rw [← exists_without t free, ← h.same, exists_without s free]

theorem defined (h : Alike mask V ks ls s t) {a : Access} (hs : List ObjId) (free : V a.place.root = false) :
    a.defined t hs = a.defined s hs := by
  rw [← defined_without t hs free, ← h.same, defined_without s hs free]

theorem setRoot (h : Alike mask V ks ls s t) {r : Root} (free : V r = false) (w : Option Held) :
    Alike mask V ks ls (s.setRoot r w) (t.setRoot r w) where
  same := by rw [← setRoot_without s free, ← setRoot_without t free, h.same]
  left := (goneRoots_setRoot free w).trans h.left
  right := (goneRoots_setRoot free w).trans h.right
  ordered := by rw [order_setRoot, order_setRoot, h.ordered]

theorem put (h : Alike mask V ks ls s t) {p : Place} {w : Option Held} (free : V p.root = false)
    (ok : s.put p w = some s') : ∃ t', t.put p w = some t' ∧ Alike mask V ks ls s' t' := by
  have hs := put_without s free w
  have ht := put_without t free w
  rw [ok] at hs
  rw [← h.same, hs] at ht
  cases there : t.put p w with
  | none =>
    rw [there] at ht
    exact absurd ht (by simp)
  | some t' =>
    rw [there] at ht
    exact ⟨t', rfl, by simpa using ht, (goneRoots_put free ok).trans h.left, (goneRoots_put free there).trans h.right,
      order_put h.ordered ok there⟩

private theorem gone_drop {act : ActId} (away : Away V act) (s : Store) :
    goneRoots V (s.dropActivation act) = goneRoots V s := by
  unfold goneRoots Store.dropActivation
  dsimp only
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n =>
    by_cases e : a = act
    · subst e
      simp [away n]
    · simp [e]
  | _ => simp

theorem drop (h : Alike mask V ks ls s t) {act : ActId} (away : Away V act) :
    Alike mask V ks ls (s.dropActivation act) (t.dropActivation act) where
  same := by rw [← drop_without, ← drop_without, h.same]
  left := (gone_drop away s).trans h.left
  right := (gone_drop away t).trans h.right
  ordered := by rw [order_drop, order_drop, h.ordered]

theorem drops {acts : List ActId} (h : Alike mask V ks ls s t) (away : ∀ act ∈ acts, Away V act) :
    Alike mask V ks ls (acts.foldl Store.dropActivation s) (acts.foldl Store.dropActivation t) := by
  induction acts generalizing s t with
  | nil => exact h
  | cons act acts ih =>
    exact ih (h.drop (away act List.mem_cons_self)) fun x hx => away x (List.mem_cons_of_mem _ hx)

theorem begins (h : Alike mask V ks ls s t) (act : ActId) :
    Alike mask V ks ls (s.beginActivation act) (t.beginActivation act) where
  same := congrArg (fun x : Store => x.beginActivation act) h.same
  left := h.left
  right := h.right
  ordered := h.ordered

theorem bind (h : Alike mask V ks ls s t) {act : ActId} (away : Away V act) (args : List (String × Held)) :
    Alike mask V ks ls (bindArgs s act args) (bindArgs t act args) := by
  have fold : ∀ (l : List (String × Held)) {s t : Store}, Alike mask V ks ls s t →
      Alike mask V ks ls (l.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) s)
        (l.foldl (fun s (n, v) => s.setRoot (.binding act n) (some v)) t) := by
    intro l
    induction l with
    | nil => intro s t h; exact h
    | cons x xs ih =>
      intro s t h
      obtain ⟨n, v⟩ := x
      exact ih (h.setRoot (away n) _)
  exact fold args (h.begins act)

private theorem filterMap_skip {α : Type} (f : Root × Held → Option α) (none : ∀ x, V x.1 = true → f x = none)
    (l : List (Root × Held)) : (l.filter fun x => !V x.1).filterMap f = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases g : (!V x.1) = true
    · rw [List.filter_cons_of_pos (by exact g), List.filterMap_cons, List.filterMap_cons, ih]
    · rw [List.filter_cons_of_neg (by exact g), List.filterMap_cons, none x (by simpa using g), ih]

private theorem roots_without {act : ActId} (away : Away V act) (u : Store) :
    (u.without V).activationRoots act = u.activationRoots act := by
  refine filterMap_skip _ (fun x g => ?_) u.roots
  obtain ⟨r, v⟩ := x
  cases r with
  | binding a n =>
    by_cases e : a = act
    · subst e
      rw [away n] at g
      cases g
    · simp [e]
  | _ => rfl

theorem activationRoots (h : Alike mask V ks ls s t) {act : ActId} (away : Away V act) :
    t.activationRoots act = s.activationRoots act := by
  rw [← roots_without away t, ← h.same, roots_without away s]

theorem orderedRoots (h : Alike mask V ks ls s t) {act : ActId} (away : Away mask act) :
    t.activationRoots act = s.activationRoots act := by
  have listed : ∀ u : Store, u.activationRoots act = (u.roots.map Prod.fst).filterMap fun r =>
      match r with
      | .binding a _ => if a == act then some r else none
      | _ => none := by
    intro u
    unfold Store.activationRoots
    rw [List.filterMap_map]
    refine congrArg (fun f => u.roots.filterMap f) (funext fun x => ?_)
    obtain ⟨r, v⟩ := x
    cases r <;> rfl
  have eq := h.ordered
  unfold order at eq
  rw [← roots_without away t, ← roots_without away s, listed, listed, eq]

theorem activation (h : Alike mask V ks ls s t) {act : ActId} (away : Away V act) :
    t.activation act = s.activation act := by
  have skip : ∀ u : Store, (u.without V).activation act = u.activation act := by
    intro u
    refine filterMap_skip _ (fun x g => ?_) u.roots
    obtain ⟨r, v⟩ := x
    cases r with
    | binding a n =>
      by_cases e : a = act
      · subst e
        rw [away n] at g
        cases g
      · simp [e]
    | _ => rfl
  rw [← skip t, ← h.same, skip s]

/-- The values an activation holds beside the copies `copies` are the same
where the bindings of it in `V` are such copies. -/
theorem held (h : Alike mask V ks ls s t) {act : ActId} {copies : List Place}
    (copied : ∀ n, V (.binding act n) = true → copies.any (fun p => p.root == .binding act n) = true) :
    t.held act copies = s.held act copies := by
  have skip : ∀ u : Store, (u.without V).held act copies = u.held act copies := by
    intro u
    refine filterMap_skip _ (fun x g => ?_) u.roots
    obtain ⟨r, v⟩ := x
    cases r with
    | binding a n =>
      by_cases e : a = act
      · subst e
        show (if (a == a && !copies.any (fun p => p.root == Root.binding a n)) = true then some v else none) = none
        rw [copied n g]
        simp
      · show (if (a == act && !copies.any (fun p => p.root == Root.binding a n)) = true then some v else none) = none
        rw [beq_eq_false_iff_ne.mpr e]
        simp
    | _ => rfl
  rw [← skip t, ← h.same, skip s]

/-- Whether an activation holds a value that has something to release, beside the
copies `copies`, is the same where each of its bindings in `V` is such a copy or
holds a value with nothing to release. -/
theorem held_work (h : Alike mask V ks ls s t) {act : ActId} {copies : List Place}
    (loose : ∀ x v, (Root.binding act x, v) ∈ ks ++ ls →
      copies.any (fun p => p.root == .binding act x) = true ∨ v.releaseWork = false) :
    (t.held act copies).any Held.releaseWork = (s.held act copies).any Held.releaseWork := by
  have skip : ∀ u : Store, (∀ x v, (Root.binding act x, v) ∈ goneRoots V u →
        copies.any (fun p => p.root == .binding act x) = true ∨ v.releaseWork = false) →
      (u.held act copies).any Held.releaseWork = ((u.without V).held act copies).any Held.releaseWork := by
    intro u free
    refine Bool.eq_iff_iff.mpr ⟨fun work => ?_, fun work => ?_⟩
    · obtain ⟨v, mem, w⟩ := List.any_eq_true.mp work
      obtain ⟨⟨r, v'⟩, among, made⟩ := List.mem_filterMap.mp mem
      refine List.any_eq_true.mpr ⟨v, List.mem_filterMap.mpr ⟨⟨r, v'⟩, List.mem_filter.mpr ⟨among, ?_⟩, made⟩, w⟩
      show (!V r) = true
      cases varied : V r with
      | false => rfl
      | true =>
        exfalso
        have gone : (r, v') ∈ goneRoots V u := List.mem_filter.mpr ⟨among, varied⟩
        cases r with
        | binding a x =>
          dsimp only at made
          split at made <;> try contradiction
          rename_i here
          cases made
          obtain ⟨same, other⟩ := (Bool.and_eq_true _ _).mp here
          obtain rfl := eq_of_beq same
          rcases free x _ gone with copy | no
          · rw [copy] at other
            cases other
          · rw [no] at w
            cases w
        | _ => exact Option.some_ne_none _ made.symm
    · obtain ⟨v, mem, w⟩ := List.any_eq_true.mp work
      obtain ⟨x, among, made⟩ := List.mem_filterMap.mp mem
      exact List.any_eq_true.mpr ⟨v, List.mem_filterMap.mpr ⟨x, (List.mem_filter.mp among).1, made⟩, w⟩
  rw [skip t fun x v m => loose x v (List.mem_append_right _ (h.right ▸ m)), ← h.same,
    ← skip s fun x v m => loose x v (List.mem_append_left _ (h.left ▸ m))]

/-- A row that accesses no place under `V` makes the same events and ends with
the same control from both stores. -/
theorem row {r : StrandReach} (code : Row P) {acc evs : List RowEvent} {ctl : Control P} (h : Alike mask V ks ls s t)
    (ok : execRow r code s acc = .ok s' evs ctl) (free : ∀ z ∈ RowEvent.accesses evs, V z.place.root = false) :
    ∃ t', execRow r code t acc = .ok t' evs ctl ∧ Alike mask V ks ls s' t' := by
  induction code generalizing s t acc with
  | read p k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i x d g
    obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
    have at_ := free _ (FrameReads.accessed (by
      rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    have d' := (h.defined _ at_).trans d
    have g' := (h.get at_).trans g
    obtain ⟨t', run, keep⟩ := ih x h ok
    exact ⟨t', by simp only [execRow, d', g']; exact run, keep⟩
  | consume p k mark ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i x u d g put
    obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
    have at_ := free _ (FrameReads.accessed (by
      rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
    have d' := (h.defined _ at_).trans d
    have g' := (h.get at_).trans g
    obtain ⟨w, put', next⟩ := h.put at_ put
    obtain ⟨t', run, keep⟩ := ih x next ok
    exact ⟨t', by simp only [execRow, d', g', put']; exact run, keep⟩
  | write p v next ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i u d put
    obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
    have at_ := free _ (FrameReads.accessed (by
      rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (rowAccess_mem_ofWrite _ _ _))))
    have d' := (h.defined _ at_).trans d
    obtain ⟨w, put', keeps⟩ := h.put at_ put
    obtain ⟨t', run, keep⟩ := ih keeps ok
    exact ⟨t', by simp only [execRow, d', put']; exact run, keep⟩
  | claim p update k ih =>
    simp only [execRow] at ok
    split at ok <;> try contradiction
    rename_i old d g
    split at ok
    · rename_i none_
      obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      have at_ := free _ (FrameReads.accessed (by
        rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
      have d' := (h.defined _ at_).trans d
      have g' := (h.get at_).trans g
      obtain ⟨t', run, keep⟩ := ih old h ok
      exact ⟨t', by simp only [execRow, d', g', none_]; exact run, keep⟩
    · rename_i new some_
      split at ok <;> try contradiction
      rename_i u put
      obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      have at_ := free _ (FrameReads.accessed (by
        rw [hm]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))))
      have d' := (h.defined _ at_).trans d
      have g' := (h.get at_).trans g
      obtain ⟨w, put', keeps⟩ := h.put at_ put
      obtain ⟨t', run, keep⟩ := ih old keeps ok
      exact ⟨t', by simp only [execRow, d', g', some_, put']; exact run, keep⟩
  | outside why => simp [execRow] at ok
  | finish c =>
    simp only [execRow, RowResult.ok.injEq] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    exact ⟨t, rfl, h⟩

/-- A guard's test that reads no place under `V` gives the same. -/
theorem test {hs : List ObjId} (T : Test) {acc reads : List Access} {b : Bool} (h : Alike mask V ks ls s t)
    (e : evalTest hs T s acc = .ok (b, reads)) (free : ∀ a ∈ reads, V a.place.root = false) :
    evalTest hs T t acc = .ok (b, reads) := by
  induction T generalizing acc with
  | read p k ih =>
    have here : V p.root = false := by
      simp only [evalTest] at e
      split at e <;> try contradiction
      obtain ⟨more, rfl⟩ := evalTest_extends _ e
      exact free _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    have d' : ({ kind := .read, place := p } : Access).defined t hs =
        ({ kind := .read, place := p } : Access).defined s hs := h.defined hs here
    have g' : t.get? p = s.get? p := h.get here
    revert e
    simp only [evalTest, d', g']
    split
    · exact fun e => e
    · exact fun e => ih _ e
    · exact fun e => e
  | result b' =>
    simp only [evalTest] at e ⊢
    exact e
  | outside why => cases e

end Alike

/-! ## The trace of a step, operation by operation -/

/-- `m` has the trace of `a` and what followed. -/
structure Goes (a m : Machine P) : Prop where
  record : m.record = a.record
  trace : a.trace.toList <+: m.trace.toList

variable {a m n : Machine P} {y : StrandId} {b : Nat}

namespace Goes

theorem refl (a : Machine P) : Goes a a := ⟨rfl, List.prefix_refl _⟩

theorem trans (h : Goes a m) (h' : Goes m n) : Goes a n := ⟨h'.record.trans h.record, h.trace.trans h'.trace⟩

/-- A change of anything but the trace. -/
theorem same (h : Goes a m) (rec : n.record = m.record) (tr : n.trace = m.trace) : Goes a n :=
  ⟨rec.trans h.record, by rw [tr]; exact h.trace⟩

theorem emit (h : Goes a m) (y : StrandId) (es : List EvKind) : Goes a (m.emit y es) := by
  refine ⟨(Guards.Log.emit_record m y es).trans h.record, ?_⟩
  cases rec : m.record with
  | true =>
    rw [emit_eq m y es rec]
    exact h.trace.trans ⟨_, (trace_toList_append _ _).symm⟩
  | false =>
    have tr : (m.emit y es).trace = m.trace := by
      unfold Machine.emit
      rw [rec]
      rfl
    rw [tr]
    exact h.trace

theorem write (h : Goes a m) {hs : List ObjId} {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) :
    Goes a n := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t _ _
  cases ok
  exact (h.same (n := { m with store := t }) rfl rfl).emit _ _

theorem writes {ps : List (Place × Held)} (h : Goes a m) {hs : List ObjId} (ok : writePairs m y hs ps = .ok n) :
    Goes a n := by
  induction ps generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact h
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    rw [writePairs] at ok
    split at ok <;> try contradiction
    rename_i first
    exact ih (h.write first) ok

theorem create (h : Goes a m) {hs : List ObjId} {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned}
    {p : Place} (ok : Kernel.create m y hs o k w v p = .ok n) : Goes a n := by
  simp only [Kernel.create] at ok
  exact ((h.same (n := { m with store := m.store.setRoot (k.root o) (some (.owned v)),
                                objects := m.objects ++ [(o, { kind := k, handles := 1 })],
                                walks := m.walks ++ [(o, w)] }) rfl rfl).emit _ _).write ok

theorem setObj (h : Goes a m) (o : ObjId) (v : Obj) : Goes a (m.setObj o v) := h.same rfl rfl

theorem share (h : Goes a m) {hs : List ObjId} {o : ObjId} {p : Place} (ok : Kernel.share m y hs o p = .ok n) :
    Goes a n := by
  unfold Kernel.share at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ((h.setObj _ _).emit _ _).write ok

theorem begin (h : Goes a m) {o : ObjId} (ok : beginStatement m y o = .ok n) : Goes a n := by
  unfold beginStatement at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact (h.setObj _ _).emit _ _

theorem endOne (h : Goes a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle m y o r = .ok (n, ps)) : Goes a n := by
  simp only [endHandle] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;>
  · cases ok
    exact (h.setObj _ _).emit _ _

theorem endMany : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Goes a m → endHandles m y os = .ok (n, ps) → Goes a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact endMany (h.endOne first) rest

theorem complete : ∀ {os : List ObjId} {m n : Machine P} {ps : List Pending},
    Goes a m → completeStatement m y os = .ok (n, ps) → Goes a n
  | [], _, _, _, h, ok => by cases ok; exact h
  | o :: os, m, n, ps, h, ok => by
    rw [completeStatement] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i rest
    cases ok
    exact complete ((h.emit _ _).endOne first) rest

theorem close (h : Goes a m) {hs : List ObjId} {p d : Place} {ps : List Pending}
    (ok : Kernel.close m y hs p d = .ok (n, ps)) : Goes a n := by
  simp only [Kernel.close] at ok
  split at ok <;> try contradiction
  rename_i t _ _ _ _
  exact ((h.same (n := { m with store := t }) rfl rfl).emit _ _).endOne ok

theorem reduceOne (h : Goes a m) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m y r acts cl = .ok n) : Goes a n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    exact (h.emit _ _).write ok
  · split at ok
    · exact (h.emit _ _).write ok
    · cases ok
      exact h.emit _ _

theorem reduceList {r : StrandReach} {acts : List ActId} :
    ∀ {cells : List CellPart} {m n : Machine P}, Goes a m → reduceParts m y r acts cells = .ok n → Goes a n
  | [], _, _, h, ok => by cases ok; exact h
  | cl :: cs, m, n, h, ok => by
    rw [reduceParts] at ok
    split at ok <;> try contradiction
    rename_i first
    exact reduceList (h.reduceOne first) ok

theorem reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat}
    (h : Goes a m) (ok : reduceCells m y r acts i cells = .ok n) : Goes a n := by
  unfold reduceCells at ok
  exact (h.emit y (familyReads acts i cells)).reduceList ok

/-- A machine of the same record and trace, with more events. -/
theorem logged {y : StrandId} {es : List EvKind} (rec : n.record = m.record) (tr : n.trace = m.trace) :
    Goes m (n.emit y es) :=
  (same (refl m) rec tr).emit y es

theorem results {r : StrandReach} :
    ∀ {ids : List StrandId} {m n : Machine P}, Goes a m → joinResults m y r ids = .ok n → Goes a n
  | [], _, _, h, ok => by cases ok; exact h
  | i :: is, m, n, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact results h ok
      | (rename_i _ hw; exact results (h.write hw) ok)

theorem starts {o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ {ms : List (P × List (String × Held))} {m : Machine P} {i : Nat}, Goes a m →
      Goes a (startMembers m y o site cells r i ms).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    exact starts ((h.same (n := startBase m y o site cells r i entry args) rfl rfl).emit _ _)

theorem inOrder {o : StrandId} {site : Nat} :
    ∀ {ms : List (P × List (String × Held))} {m : Machine P} {i : Nat}, Goes a m →
      Goes a (inOrderMembers m o site i ms).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [inOrderMembers_cons]
    exact inOrder (h.same (n := inOrderNext m o site i args) rfl rfl)

/-- The operations of a control keep the trace a machine `x` had. -/
theorem walk [Code C P] (c : C) (env : Env) (s : StrandId) (x : Machine P) :
    ControlWalk c env s fun (_ m : Machine P) => Goes x m where
  set := fun h _ _ _ _ _ _ _ _ => h.same rfl rfl
  emit := fun h _ _ _ => h.emit _ _
  ended := fun h => h.same rfl rfl
  drop := fun h _ _ => h.same rfl rfl
  write := fun h ok _ => h.write ok
  counts := fun h _ _ _ _ => h.same rfl rfl
  call := fun {_ m _ o args} h _ _ =>
    ((h.same (n := { m with store := bindArgs m.store (o, (m.counts o).acts) args }) rfl rfl).emit _ _).same rfl rfl
  start := fun h _ _ _ => by
    refine Goes.emit ?_ _ _
    exact h.same rfl rfl
  launch := fun h _ _ => starts h
  inOrder := fun h _ _ => inOrder h
  create := fun h _ ok _ _ _ => (h.create ok).same rfl rfl
  share := fun h ok _ _ => h.share ok
  close := fun h ok _ _ _ _ _ _ _ _ _ _ => (h.close ok).same rfl rfl
  begin := fun h ok _ => h.begin ok
  complete := fun h ok _ _ _ _ _ _ _ _ => (h.complete ok).same rfl rfl
  reduce := fun h ok _ => h.reduceAll ok
  results := fun h ok _ => h.results ok
  commit := fun h => h.same rfl rfl
  note := fun h => h.same rfl rfl

end Goes

/-- A step's accesses miss every varied part, including those below
the same root as an access. -/
def QuietAt (varies : Place → Prop) (b : Nat) (m : Machine P) : Prop :=
  ∀ e ∈ m.trace.toList.drop b, ∀ a, e.kind = .access a →
    ∀ p, varies p → p.overlaps a.place = false

/-- No access since event `b` is of a place under `V`. -/
def Quiet (V : Root → Bool) (b : Nat) (m : Machine P) : Prop :=
  ∀ e ∈ m.trace.toList.drop b, ∀ a, e.kind = .access a → V a.place.root = false

/-- A machine that records its events, `b` of them made before. -/
structure Open (b : Nat) (m : Machine P) : Prop where
  record : m.record = true
  old : b ≤ m.trace.size

theorem Open.goes (h : Open b a) (g : Goes a m) : Open b m := by
  refine ⟨g.record.trans h.record, Nat.le_trans h.old ?_⟩
  simpa using g.trace.length_le

theorem Quiet.back (q : Quiet V b m) (g : Goes a m) (h : Open b a) : Quiet V b a := by
  intro e he x kind
  obtain ⟨more, eq⟩ := g.trace
  refine q e ?_ x kind
  rw [← eq, List.drop_append_of_le_length (by simpa using h.old)]
  exact List.mem_append_left _ he

theorem Quiet.new {es : List EvKind} (q : Quiet V b (m.emit y es)) (h : Open b m) {x : Access}
    (mem : EvKind.access x ∈ es) : V x.place.root = false := by
  obtain ⟨e, he, kind⟩ := emitted_kind (m := m) (y := y) mem
  refine q e ?_ x kind
  rw [emit_eq m y es h.record]
  show e ∈ (m.trace ++ (emitted m y es).toArray).toList.drop b
  rw [trace_toList_append, List.drop_append_of_le_length (by simpa using h.old)]
  exact List.mem_append_right _ he

end Varied
end Kernel
