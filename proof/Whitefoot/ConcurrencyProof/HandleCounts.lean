import Whitefoot.ConcurrencyProof.CleanupMachines
import Whitefoot.ConcurrencyProof.ReplayOwed
import Whitefoot.ConcurrencyProof.StepCounts

/-!
# A step where objects have other handle counts (`StepsIgnoreHandleCounts`)

A step reads an object's count of handles in three places: a share and the
beginning of an atomic statement ask that it is not zero, and the end of a
handle asks that and whether it ends the last. So the step from a machine
with other counts (`Machine.recount`) is compared with the step from the
machine itself, operation by operation, as `ForgetProof.lean` compares two
runs. An operation that reads no count gives the recounted machine or the same
failure (`Write`); one that does is taken where the new count covers its ends.
Only the ends of life it queues differ.
-/

namespace Kernel
namespace HandleCounts

variable {C P : Type} {a b m : Machine P} {u d : ObjId → Nat} {s : StrandId}

/-! ## The two machines -/

/-- `b` is `a` recounted. -/
def Re (u d : ObjId → Nat) (a b : Machine P) : Prop := b = a.recount u d

theorem recount_obj? (a : Machine P) (o : ObjId) :
    (a.recount u d).obj? o = (a.obj? o).map (·.recount (u o) (d o)) := by
  simp only [Machine.obj?, Machine.recount]
  induction a.objects with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases e : x.1 = o
    · subst e
      simp
    · have miss : (x.1 == o) = false := by simpa using e
      simp only [miss]
      exact ih

theorem recount_setObj (a : Machine P) (o : ObjId) (ob : Obj) :
    (a.recount u d).setObj o (ob.recount (u o) (d o)) = (a.setObj o ob).recount u d := by
  simp only [Machine.setObj, Machine.recount, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨i, x⟩ := x
  by_cases e : i = o
  · subst e
    simp
  · simp [e]

theorem recount_same {x y : Nat} (e : x = y) (ob : Obj) : ob.recount x y = ob := by
  subst e
  simp [Obj.recount]

namespace Re

theorem store (h : Re u d a b) : b.store = a.store := by obtain rfl := h; rfl
theorem strands (h : Re u d a b) : b.strands = a.strands := by obtain rfl := h; rfl
theorem strand? (h : Re u d a b) (s : StrandId) : b.strand? s = a.strand? s := by obtain rfl := h; rfl
theorem counts (h : Re u d a b) (s : StrandId) : b.counts s = a.counts s := by obtain rfl := h; rfl
theorem origin (h : Re u d a b) (s : StrandId) : b.originOf s = a.originOf s := by obtain rfl := h; rfl
theorem walk (h : Re u d a b) (o : ObjId) : b.walk? o = a.walk? o := by obtain rfl := h; rfl
theorem ended (h : Re u d a b) : b.ended = a.ended := by obtain rfl := h; rfl
theorem size (h : Re u d a b) : b.trace.size = a.trace.size := by obtain rfl := h; rfl

theorem obj (h : Re u d a b) (o : ObjId) : b.obj? o = (a.obj? o).map (·.recount (u o) (d o)) := by
  obtain rfl := h
  exact recount_obj? a o

theorem withStore (h : Re u d a b) (t : Store) : Re u d { a with store := t } { b with store := t } := by
  obtain rfl := h; rfl

theorem finish (h : Re u d a b) (v : Held) : Re u d { a with ended := some v } { b with ended := some v } := by
  obtain rfl := h; rfl

theorem setObj (h : Re u d a b) (o : ObjId) (ob : Obj) :
    Re u d (a.setObj o ob) (b.setObj o (ob.recount (u o) (d o))) := by
  obtain rfl := h
  exact recount_setObj a o ob

theorem setCounts (h : Re u d a b) (s : StrandId) (c : Counts) : Re u d (a.setCounts s c) (b.setCounts s c) := by
  obtain rfl := h; rfl

theorem push (h : Re u d a b) (st : Strand P) :
    Re u d { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] } := by
  obtain rfl := h; rfl

theorem key (h : Re u d a b) (x : StrandId × MemberKey) :
    Re u d { a with members := a.members ++ [x] } { b with members := b.members ++ [x] } := by
  obtain rfl := h; rfl

theorem set (h : Re u d a b) (st : Strand P) : Re u d (a.setStrand st) (b.setStrand st) := by
  obtain rfl := h; rfl

theorem mark (h : Re u d a b) (n : Nat) : Re u d (a.markHost n) (b.markHost n) := by
  obtain rfl := h; rfl

theorem commit (h : Re u d a b) (es : List Effect) : Re u d (Kernel.commit a es) (Kernel.commit b es) := by
  obtain rfl := h; rfl

theorem dropActivations (h : Re u d a b) (acts : List ActId) :
    Re u d (a.dropActivations acts) (b.dropActivations acts) := by
  obtain rfl := h; rfl

theorem emit (h : Re u d a b) (s : StrandId) (ks : List EvKind) : Re u d (a.emit s ks) (b.emit s ks) := by
  obtain rfl := h
  show (a.recount u d).emit s ks = (a.emit s ks).recount u d
  unfold Machine.emit
  by_cases hr : a.record = true
  · have hr' : (a.recount u d).record = true := hr
    rw [ite_eq_left hr, ite_eq_left hr']
    rfl
  · have hr' : ¬ (a.recount u d).record = true := hr
    rw [ite_eq_right hr, ite_eq_right hr']
    rfl

theorem activationEnd (h : Re u d a b) : Kernel.activationEnd b = Kernel.activationEnd a := by
  obtain rfl := h; rfl

theorem emitActivationEnds (h : Re u d a b) (s : StrandId) (acts : List ActId) :
    Re u d (a.emit s (acts.flatMap (Kernel.activationEnd a))) (b.emit s (acts.flatMap (Kernel.activationEnd b))) := by
  rw [h.activationEnd]
  exact h.emit s _

theorem emitActivationEnd (h : Re u d a b) (s : StrandId) (act : ActId) :
    Re u d (a.emit s (Kernel.activationEnd a act)) (b.emit s (Kernel.activationEnd b act)) := by
  rw [h.activationEnd]
  exact h.emit s _

theorem lastReturn (h : Re u d a b) (s : StrandId) (act : ActId) :
    Re u d (a.lastReturn s act) (b.lastReturn s act) := by
  by_cases hc : act = (s, 0)
  · rw [Machine.lastReturn_first hc, Machine.lastReturn_first hc]
    exact h
  · rw [Machine.lastReturn_replaced hc, Machine.lastReturn_replaced hc]
    exact (h.emitActivationEnd s act).dropActivations [act]

theorem claims (h : Re u d a b) (xs : List Access) : Re u d (a.noteClaims xs) (b.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [h.obj]
    split
    · rename_i w _ _
      cases a.obj? w with
      | none => exact h
      | some ob => exact h.setObj w { ob with claims := ob.claims + 1 }
    · exact h

/-- A record's fields but its count, looked up in either machine. -/
theorem objView {α : Type} (h : Re u d a b) (f : Obj → α) (same : ∀ ob x y, f (Obj.recount ob x y) = f ob) (o : ObjId) :
    (b.obj? o).map f = (a.obj? o).map f := by
  rw [h.obj, Option.map_map]
  cases a.obj? o with
  | none => rfl
  | some ob => exact congrArg some (same ob _ _)

end Re

/-! ## Operations that read no count -/

inductive Write (u d : ObjId → Nat) : Except String (Machine P) → Except String (Machine P) → Prop
  | error (e e' : String) : Write u d (.error e) (.error e')
  | ok {m n : Machine P} (h : Re u d m n) : Write u d (.ok m) (.ok n)

namespace Write

variable {x y : Except String (Machine P)}

theorem out (p : Write u d x y) : (∃ e e', x = .error e ∧ y = .error e') ∨
    ∃ m n, Re u d m n ∧ x = .ok m ∧ y = .ok n := by
  cases p with
  | error e e' => exact .inl ⟨e, e', rfl, rfl⟩
  | ok h => exact .inr ⟨_, _, h, rfl, rfl⟩

theorem ok_ok (p : Write u d x y) {m n : Machine P} (hx : x = .ok m) (hy : y = .ok n) : Re u d m n := by
  subst hx hy
  cases p with
  | ok h => exact h

theorem ok_error (p : Write u d x y) {m : Machine P} {e : String} (hx : x = .ok m) (hy : y = .error e) :
    False := by
  subst hx hy
  cases p

end Write

theorem Re.write (h : Re u d a b) (s : StrandId) (hs : List ObjId) (p : Place) (v : Held) :
    Write u d (lifecycleWrite a s hs p v) (lifecycleWrite b s hs p v) := by
  simp only [lifecycleWrite, h.store]
  split
  · exact .ok ((h.withStore _).emit _ _)
  · exact .error _ _

theorem Re.writePairs (h : Re u d a b) (s : StrandId) (hs : List ObjId) (ps : List (Place × Held)) :
    Write u d (Kernel.writePairs a s hs ps) (Kernel.writePairs b s hs ps) := by
  induction ps generalizing a b with
  | nil => exact .ok h
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    simp only [Kernel.writePairs]
    rcases (h.write s hs q v).out with ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .error _ _
    · exact ih he

theorem Re.create (h : Re u d a b) (s : StrandId) (hs : List ObjId) {o : ObjId} (same : u o = d o)
    (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) (p : Place) :
    Write u d (Kernel.create a s hs o kind w v p) (Kernel.create b s hs o kind w v p) := by
  let add : Machine P → Machine P := fun m =>
    { m with store := m.store.setRoot (kind.root o) (some (.owned v)),
             objects := m.objects ++ [(o, { kind, handles := 1 })], walks := m.walks ++ [(o, w)] }
  have ha : Re u d (add a) (add b) := by
    obtain rfl := h
    show add (a.recount u d) = (add a).recount u d
    simp only [add, Machine.recount, List.map_append, List.map_cons, List.map_nil, recount_same same]
  exact (ha.emit s [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]).write
    s hs p (.owned (.handle o))

/-- An end of life reads no count, and queues the same release. -/
theorem Re.life (h : Re u d a b) (s : StrandId) (o : ObjId) (r : Option Place) {ps : List Pending}
    (ok : endOfLife a s o r = .ok (m, ps)) : ∃ n, endOfLife b s o r = .ok (n, ps) ∧ Re u d m n := by
  cases ho : a.obj? o with
  | none => simp [endOfLife, ho] at ok
  | some ob =>
    have hb : b.obj? o = some (ob.recount (u o) (d o)) := by rw [h.obj, ho]; rfl
    have he := (h.setObj o { ob with live := false }).emit s [.endOfLife o r.isSome]
    have same : { ob.recount (u o) (d o) with live := false } =
      ({ ob with live := false } : Obj).recount (u o) (d o) := rfl
    have kind : (ob.recount (u o) (d o)).kind = ob.kind := rfl
    have live : (ob.recount (u o) (d o)).live = ob.live := rfl
    simp only [endOfLife, ho] at ok
    simp only [endOfLife, hb, same, kind, live, he.store, he.walk]
    split at ok
    · cases ok
    · rename_i alive
      rw [ite_eq_right alive]
      cases r with
      | none =>
        dsimp only at ok ⊢
        split at ok
        · rename_i w hw
          cases ok
          simp only [hw]
          exact ⟨_, rfl, he⟩
        · cases ok
      | some r =>
        dsimp only at ok ⊢
        split at ok
        · cases ok
        · rename_i there
          rw [ite_eq_right there]
          split at ok
          · cases ok
          · rename_i state hs
            simp only [hs]
            split at ok
            · cases ok
            · rename_i t put
              cases ok
              simp only [put]
              exact ⟨_, rfl, (he.withStore t).emit _ _⟩

/-! ## Members, joins and cells -/

private def Together (u d : ObjId → Nat) {α : Type} (x y : Machine P × List α) : Prop :=
  Re u d x.1 y.1 ∧ y.2 = x.2

private theorem Together.cons {α : Type} {x y : Machine P × List α} {v : α} (h : Together u d x y) :
    Together u d (x.1, v :: x.2) (y.1, v :: y.2) :=
  ⟨h.1, congrArg (List.cons v) h.2⟩

private theorem start (h : Re u d a b) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (i : Nat) (ms : List (P × List (String × Held))) :
    Together u d (startMembers a s o site cs r i ms) (startMembers b s o site cs r i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [startMembers, h.counts, h.store]
    apply Together.cons
    apply ih
    exact ((((h.withStore _).push _).key _).setCounts _ _).emit _ _

private theorem inOrder (h : Re u d a b) (o : StrandId) (site i : Nat)
    (ms : List (P × List (String × Held))) :
    Together u d (inOrderMembers a o site i ms) (inOrderMembers b o site i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [inOrderMembers, h.counts, h.store]
    apply Together.cons
    apply ih
    exact ((h.withStore _).key _).setCounts _ _

private theorem reduce (h : Re u d a b) (s : StrandId) (r : StrandReach) (acts : List ActId) (i : Nat)
    (c : Cell) : Write u d (reduceCell a s r acts i c) (reduceCell b s r acts i c) := by
  simp only [reduceCell, h.store]
  split
  · split
    · split
      · exact .error _ _
      · exact (h.emit _ _).write _ _ _ _
    · exact .error _ _
  · split
    · exact (h.emit _ _).write _ _ _ _
    · exact .ok (h.emit _ _)

private theorem reduceAll (h : Re u d a b) (s : StrandId) (r : StrandReach) (acts : List ActId) (i : Nat)
    (cs : List Cell) : Write u d (reduceCells a s r acts i cs) (reduceCells b s r acts i cs) := by
  induction cs generalizing a b i with
  | nil => exact .ok h
  | cons c cs ih =>
    simp only [reduceCells]
    rcases (reduce h s r acts i c).out with ⟨_, _, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _ _
    · exact ih he _

private theorem results (h : Re u d a b) (s : StrandId) (r : StrandReach) (ids : List StrandId) :
    Write u d (joinResults a s r ids) (joinResults b s r ids) := by
  induction ids generalizing a b with
  | nil => exact .ok h
  | cons i ids ih =>
    simp only [joinResults, h.strand?]
    cases a.strand? i with
    | none => exact ih h
    | some x =>
      dsimp only
      cases x.resultTo with
      | none => exact ih h
      | some p =>
        cases x.result with
        | none => exact .error _ _
        | some v =>
          dsimp only
          rcases (h.write s r.writeHolding (p.redirectBy r.redirect) v).out with
            ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
          · exact .error _ _
          · exact ih he

/-! ## Operations that read a count -/

/-- The new count of each object whose count changes is not zero, and the
object has a handle. -/
def Fine (u d : ObjId → Nat) (a : Machine P) : Prop :=
  ∀ o, u o ≠ d o → 0 < a.countOf o ∧ d o < a.countOf o + u o

theorem countOf_of {o : ObjId} {ob : Obj} (h : a.obj? o = some ob) : a.countOf o = ob.handles := by
  simp [Machine.countOf, h]

theorem countOf_same (h : b.objects = a.objects) (o : ObjId) : b.countOf o = a.countOf o := by
  simp only [Machine.countOf, Machine.obj?, h]

theorem countOf_emit (a : Machine P) (s : StrandId) (ks : List EvKind) (o : ObjId) :
    (a.emit s ks).countOf o = a.countOf o := countOf_same (ReplayOwed.emit_objects a s ks) o

theorem countOf_claims : ∀ (xs : List Access) (a : Machine P) (o : ObjId),
    (a.noteClaims xs).countOf o = a.countOf o
  | [], _, _ => rfl
  | x :: xs, a, o => by
    rw [FrameStep.noteClaims_cons, countOf_claims xs]
    simp only [Machine.noteClaims, List.foldl]
    split
    · rename_i w _ _
      cases ho : a.obj? w with
      | none => rfl
      | some ob =>
        simp only [Machine.countOf, ReplayOwed.obj_set]
        by_cases e : o = w
        · subst e
          simp [ho]
        · simp [e]
    · rfl

theorem Re.share (h : Re u d a b) (fine : Fine u d a) {hs : List ObjId} {o : ObjId} {p : Place}
    (ok : Kernel.share a s hs o p = .ok m) : ∃ n, Kernel.share b s hs o p = .ok n ∧ Re u d m n := by
  simp only [Kernel.share] at ok ⊢
  cases ho : a.obj? o with
  | none => simp [ho] at ok
  | some ob =>
    simp only [h.obj, ho, Option.map_some] at ok ⊢
    split at ok
    · rename_i pos
      have pos : ob.handles ≠ 0 := by simpa using pos
      have cover : u o = d o ∨ d o < ob.handles + u o := by
        by_cases e : u o = d o
        · exact .inl e
        · exact .inr (countOf_of ho ▸ (fine o e).2)
      have pos' : ((ob.recount (u o) (d o)).handles != 0) = true := by
        simp only [Obj.recount, bne_iff_ne]
        omega
      have same : { ob.recount (u o) (d o) with handles := (ob.recount (u o) (d o)).handles + 1 } =
          ({ ob with handles := ob.handles + 1 } : Obj).recount (u o) (d o) := by
        simp only [Obj.recount, Obj.mk.injEq, true_and, and_true]
        omega
      rw [ite_eq_left pos', same]
      rcases (((h.setObj o { ob with handles := ob.handles + 1 }).emit s [.share o]).write s hs p
        (.owned (.handle o))).out with ⟨_, _, hl, _⟩ | ⟨_, n, he, hl, hr⟩
      · rw [hl] at ok
        cases ok
      · rw [hl] at ok
        cases ok
        exact ⟨n, hr, he⟩
    · cases ok

theorem Re.beginAtomic (h : Re u d a b) (fine : Fine u d a) {o : ObjId}
    (ok : beginStatement a s o = .ok m) : ∃ n, beginStatement b s o = .ok n ∧ Re u d m n := by
  simp only [beginStatement] at ok ⊢
  cases ho : a.obj? o with
  | none => simp [ho] at ok
  | some ob =>
    simp only [h.obj, ho, Option.map_some] at ok ⊢
    split at ok
    · rename_i pos
      have pos : ob.handles ≠ 0 := by simpa using pos
      have cover : u o = d o ∨ d o < ob.handles + u o := by
        by_cases e : u o = d o
        · exact .inl e
        · exact .inr (countOf_of ho ▸ (fine o e).2)
      have pos' : ((ob.recount (u o) (d o)).handles != 0) = true := by
        simp only [Obj.recount, bne_iff_ne]
        omega
      have same : { ob.recount (u o) (d o) with handles := (ob.recount (u o) (d o)).handles + 1 } =
          ({ ob with handles := ob.handles + 1 } : Obj).recount (u o) (d o) := by
        simp only [Obj.recount, Obj.mk.injEq, true_and, and_true]
        omega
      rw [ite_eq_left pos', same]
      cases ok
      exact ⟨_, rfl, (h.setObj o { ob with handles := ob.handles + 1 }).emit s [.atomicBegin o]⟩
    · cases ok

/-- An object's record with one of its handles ended. -/
def less (ob : Obj) : Obj := { ob with handles := ob.handles - 1, ended := ob.ended + 1 }

/-- What the end of a handle of `o` queues where its count was `h`. -/
def lifeOf (o : ObjId) (r : Option Place) (k : ObjKind) (h : Nat) : List Pending :=
  if h = 1 then [.endOfLife o (if k == .shared then r else none)] else []

theorem endHandle_shape {o : ObjId} {r : Option Place} {ob : Obj} (ho : a.obj? o = some ob)
    (pos : ob.handles ≠ 0) : endHandle a s o r =
      .ok ((a.setObj o (less ob)).emit s [.handleEnd o], lifeOf o r ob.kind ob.handles) := by
  have some' : (ob.handles == 0) = false := by simpa using pos
  simp only [endHandle, ho, some', Bool.false_eq_true, ↓reduceIte, lifeOf, less]
  by_cases one : ob.handles = 1
  · simp [one]
  · have more : (ob.handles - 1 == 0) = false := by
      rw [beq_eq_false_iff_ne]
      omega
    simp [one, more]

theorem endHandle_pos {o : ObjId} {r : Option Place} {ps : List Pending} (ok : endHandle a s o r = .ok (m, ps)) :
    ∃ ob, a.obj? o = some ob ∧ ob.handles ≠ 0 := by
  cases ho : a.obj? o with
  | none => simp [endHandle, ho] at ok
  | some ob =>
    refine ⟨ob, rfl, fun zero => ?_⟩
    simp [endHandle, ho, zero] at ok

theorem due_lifeOf (o : ObjId) (r : Option Place) (k : ObjKind) (h : Nat) (x : ObjId) :
    Reachability.due (lifeOf o r k h) x = if x = o ∧ h = 1 then 1 else 0 := by
  unfold lifeOf Reachability.due
  by_cases one : h = 1
  · by_cases e : x = o
    · subst e
      simp [one]
    · simp [one, e, Ne.symm e]
  · simp [one]

/-- The end of a handle counts one off its object. -/
theorem endHandle_count {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle a s o r = .ok (m, ps)) (x : ObjId) :
    m.countOf x + [o].count x = a.countOf x ∧ Reachability.due ps x = lifeOwed ([o].count x) (a.countOf x) := by
  obtain ⟨ob, ho, pos⟩ := endHandle_pos ok
  rw [endHandle_shape ho pos] at ok
  cases ok
  rw [countOf_emit, due_lifeOf]
  by_cases e : x = o
  · subst e
    simp only [Machine.countOf, ReplayOwed.obj_set, ho, less, lifeOwed, List.count_cons_self, List.count_nil]
    refine ⟨by simp; omega, ?_⟩
    by_cases one : ob.handles = 1
    · simp [one]
    · simp [one, Ne.symm one]
  · have none' : [o].count x = 0 := by simp [Ne.symm e]
    rw [none']
    refine ⟨?_, by simp [e, lifeOwed]⟩
    simp [Machine.countOf, ReplayOwed.obj_set, e]

theorem Re.endOne (h : Re u d a b) {o : ObjId} {r : Option Place} {ps : List Pending}
    (enough : u o ≠ d o → d o < a.countOf o + u o) (ok : endHandle a s o r = .ok (m, ps)) :
    ∃ n qs, endHandle b s o r = .ok (n, qs) ∧ Re u d m n ∧
      ps.filter (keepsOwed u d) = qs.filter (keepsOwed u d) := by
  obtain ⟨ob, ho, pos⟩ := endHandle_pos ok
  rw [endHandle_shape ho pos] at ok
  cases ok
  rw [countOf_of ho] at enough
  have hb : b.obj? o = some (ob.recount (u o) (d o)) := by rw [h.obj, ho]; rfl
  have cover : u o = d o ∨ d o < ob.handles + u o := by
    by_cases e : u o = d o
    · exact .inl e
    · exact .inr (enough e)
  have pos' : (ob.recount (u o) (d o)).handles ≠ 0 := by
    simp only [Obj.recount]
    omega
  have same : less (ob.recount (u o) (d o)) = (less ob).recount (u o) (d o) := by
    simp only [Obj.recount, less, Obj.mk.injEq, true_and, and_true]
    omega
  refine ⟨_, _, endHandle_shape hb pos', ?_, ?_⟩
  · rw [same]
    exact (h.setObj o (less ob)).emit s [.handleEnd o]
  · by_cases e : u o = d o
    · rw [recount_same e]
    · have gone : ∀ k h, (lifeOf o r k h).filter (keepsOwed u d) = [] := by
        intro k h
        unfold lifeOf
        split
        · simp [keepsOwed, e]
        · rfl
      rw [gone, gone]

/-- The ends of handles of several objects count each off, and queue the end
of an object's life where they end the last. -/
theorem endHandles_count {os : List ObjId} : ∀ {a : Machine P} {ps : List Pending},
    endHandles a s os = .ok (m, ps) → ∀ x, m.countOf x + os.count x = a.countOf x ∧
      Reachability.due ps x = lifeOwed (os.count x) (a.countOf x) := by
  induction os with
  | nil =>
    intro a ps ok x
    cases ok
    exact ⟨rfl, by simp [Reachability.due, lifeOwed]⟩
  | cons o os ih =>
    intro a ps ok x
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i n p first
      split at ok
      · cases ok
      · rename_i k q rest
        cases ok
        have one := endHandle_count first x
        have more := ih rest x
        have split : (o :: os).count x = [o].count x + os.count x := by
          rw [← List.count_append]; rfl
        rw [Reachability.due_append, one.2, more.2, split]
        refine ⟨by omega, ?_⟩
        simp only [lifeOwed]
        repeat' split
        all_goals omega

theorem Re.endMany {os : List ObjId} : ∀ {a b : Machine P} {ps : List Pending}, Re u d a b →
    (∀ x, u x ≠ d x → d x + os.count x ≤ a.countOf x + u x) →
    endHandles a s os = .ok (m, ps) →
    ∃ n qs, endHandles b s os = .ok (n, qs) ∧ Re u d m n ∧
      ps.filter (keepsOwed u d) = qs.filter (keepsOwed u d) := by
  induction os with
  | nil =>
    intro a b ps h _ ok
    cases ok
    exact ⟨b, [], rfl, h, rfl⟩
  | cons o os ih =>
    intro a b ps h enough ok
    have split : ∀ x, (o :: os).count x = [o].count x + os.count x := fun x => by
      rw [← List.count_append]; rfl
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i n p first
      split at ok
      · cases ok
      · rename_i k q rest
        cases ok
        obtain ⟨n', p', first', hn, fp⟩ := h.endOne (fun e => by
          have := enough o e
          rw [List.count_cons_self] at this
          omega) first
        obtain ⟨k', q', rest', hk, fq⟩ := ih hn (fun x e => by
          have := enough x e
          rw [split] at this
          have := (endHandle_count first x).1
          omega) rest
        refine ⟨k', p' ++ q', ?_, hk, by rw [List.filter_append, List.filter_append, fp, fq]⟩
        rw [endHandles]
        simp only [first', rest']

end HandleCounts
end Kernel
