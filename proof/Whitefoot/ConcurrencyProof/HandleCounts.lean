module

public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.ConcurrencyProof.ReplayOwed
public import Whitefoot.ConcurrencyProof.StepCounts
public import Whitefoot.OwnProofs.Strands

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

@[expose] public section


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

theorem finish (h : Re u d a b) (v : List Held) : Re u d { a with ended := some v } { b with ended := some v } := by
  obtain rfl := h; rfl

theorem setObj (h : Re u d a b) (o : ObjId) (ob : Obj) :
    Re u d (a.setObj o ob) (b.setObj o (ob.recount (u o) (d o))) := by
  obtain rfl := h
  exact recount_setObj a o ob

theorem setCounts (h : Re u d a b) (s : StrandId) (c : Counts) : Re u d (a.setCounts s c) (b.setCounts s c) := by
  obtain rfl := h; rfl

theorem noteLaunch (h : Re u d a b) (o : StrandId) (site : Nat) (pt : P) :
    Re u d (a.noteLaunch o site pt) (b.noteLaunch o site pt) := by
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

/-- What an end of life does once the object is marked dead in `m`. -/
def lifeRest (m : Machine P) (s : StrandId) (o : ObjId) (root : Place) :
    Option Place → Except String (Machine P × List Pending)
  | none =>
    match m.walk? o with
    | some walk => .ok (m, [.release root walk])
    | none => .error "the end of life of an object whose creation gave no walk"
  | some r =>
    if !m.store.placeExists r then .error "a close whose place does not exist" else
    match m.store.get? root with
    | none => .error "the end of life of an object whose root holds no value"
    | some state =>
      match (m.store.setRoot root.root none).put r (some state.received) with
      | none => .error "a close whose place names no part"
      | some store =>
        .ok (({ m with store } : Machine P).emit s
          [.access { kind := .consume, place := root }, .access { kind := .write, place := r }], [])

theorem endOfLife_shape {o : ObjId} {ob : Obj} (ho : a.obj? o = some ob) (alive : ob.live = true)
    (r : Option Place) : endOfLife a s o r =
      lifeRest ((a.setObj o { ob with live := false }).emit s [.endOfLife o r.isSome]) s o
        ⟨ob.kind.root o, []⟩ r := by
  simp only [endOfLife, ho, alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases r <;> rfl

theorem Re.lifeRest (h : Re u d a b) (s : StrandId) (o : ObjId) (root : Place) (r : Option Place)
    {ps : List Pending} (ok : HandleCounts.lifeRest a s o root r = .ok (m, ps)) :
    ∃ n, HandleCounts.lifeRest b s o root r = .ok (n, ps) ∧ Re u d m n := by
  cases r with
  | none =>
    simp only [HandleCounts.lifeRest, h.walk] at ok ⊢
    split at ok
    · cases ok
      exact ⟨_, rfl, h⟩
    · cases ok
  | some r =>
    simp only [HandleCounts.lifeRest, h.store] at ok ⊢
    split at ok
    · cases ok
    · rename_i there
      rw [ite_eq_right there]
      split at ok
      · cases ok
      · split at ok
        · cases ok
        · cases ok
          exact ⟨_, rfl, (h.withStore _).emit _ _⟩

/-- An end of life reads no count, and queues the same release. -/
theorem Re.life (h : Re u d a b) (s : StrandId) (o : ObjId) (r : Option Place) {ps : List Pending}
    (ok : endOfLife a s o r = .ok (m, ps)) : ∃ n, endOfLife b s o r = .ok (n, ps) ∧ Re u d m n := by
  cases ho : a.obj? o with
  | none => simp [endOfLife, ho] at ok
  | some ob =>
    have hb : b.obj? o = some (ob.recount (u o) (d o)) := by rw [h.obj, ho]; rfl
    cases alive : ob.live with
    | false => simp [endOfLife, ho, alive] at ok
    | true =>
      rw [endOfLife_shape ho alive] at ok
      rw [endOfLife_shape hb alive]
      exact ((h.setObj o { ob with live := false }).emit s [.endOfLife o r.isSome]).lifeRest s o _ r ok

/-! ## Members, joins and cells -/

def Together (u d : ObjId → Nat) {α : Type} (x y : Machine P × List α) : Prop :=
  Re u d x.1 y.1 ∧ y.2 = x.2

theorem Together.cons {α : Type} {x y : Machine P × List α} {v : α} (h : Together u d x y) :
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

private theorem reduce (h : Re u d a b) (s : StrandId) (r : StrandReach) (acts : List ActId)
    (c : CellPart) : Write u d (reduceCell a s r acts c) (reduceCell b s r acts c) := by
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

private theorem reduceEach (h : Re u d a b) (s : StrandId) (r : StrandReach) (acts : List ActId)
    (cs : List CellPart) : Write u d (reduceParts a s r acts cs) (reduceParts b s r acts cs) := by
  induction cs generalizing a b with
  | nil => exact .ok h
  | cons c cs ih =>
    simp only [reduceParts]
    rcases (reduce h s r acts c).out with ⟨_, _, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _ _
    · exact ih he

private theorem reduceAll (h : Re u d a b) (s : StrandId) (r : StrandReach) (acts : List ActId) (i : Nat)
    (cs : List Cell) : Write u d (reduceCells a s r acts i cs) (reduceCells b s r acts i cs) := by
  unfold reduceCells
  rw [h.store]
  exact reduceEach (h.emit _ _) s r acts _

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
  ∀ o, u o ≠ d o → 0 < a.outstanding o ∧ d o < a.outstanding o + u o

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
        · exact .inr (outstanding_some ho ▸ (fine o e).2)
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
        · exact .inr (outstanding_some ho ▸ (fine o e).2)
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

theorem Fine.begun (h : Fine u d a) {o : ObjId} (ok : beginStatement a s o = .ok m) : Fine u d m := by
  intro i e
  have old := h i e
  have le : a.outstanding i ≤ m.outstanding i := by
    simp only [beginStatement] at ok
    split at ok
    · rename_i ob found
      split at ok
      · cases ok
        unfold Machine.outstanding
        rw [HeldLive.obj?_emit]
        by_cases same : i = o
        · subst same
          rw [HeldLive.obj?_setObj_self, found]
          exact Nat.le_succ _
        · rw [FrameStep.obj?_setObj_other _ _ same]
          exact Nat.le_refl _
      · cases ok
    · cases ok
  omega

/-- What makes the first machine's begins succeed makes the second's. -/
theorem Re.beginAll (h : Re u d a b) (fine : Fine u d a) {os : List ObjId}
    (ok : beginStatements a s os = .ok m) : ∃ n, beginStatements b s os = .ok n ∧ Re u d m n := by
  induction os generalizing a b with
  | nil =>
    simp only [beginStatements, Except.ok.injEq] at ok
    exact ⟨b, rfl, ok ▸ h⟩
  | cons o os ih =>
    simp only [beginStatements] at ok ⊢
    split at ok
    · cases ok
    · rename_i a' first
      obtain ⟨b', hb, he⟩ := h.beginAtomic fine first
      rw [hb]
      exact ih he (fine.begun first) ok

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

/-- The end of a handle counts one off its object, and queues the end of its
life where it is the last. -/
theorem endHandle_count {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle a s o r = .ok (m, ps)) (x : ObjId) :
    m.outstanding x + [o].count x = a.outstanding x ∧
      Reachability.due ps x = lifeOwed ([o].count x) (a.outstanding x) := by
  refine ⟨outstanding_endHandle ok x, ?_⟩
  obtain ⟨ob, ho, pos⟩ := endHandle_pos ok
  rw [endHandle_shape ho pos] at ok
  cases ok
  rw [due_lifeOf]
  by_cases e : x = o
  · subst e
    rw [outstanding_some ho]
    by_cases one : ob.handles = 1
    · simp [lifeOwed, one]
    · simp [lifeOwed, one, Ne.symm one]
  · simp [lifeOwed, e, Ne.symm e]

theorem Re.endOne (h : Re u d a b) {o : ObjId} {r : Option Place} {ps : List Pending}
    (enough : u o ≠ d o → d o < a.outstanding o + u o) (ok : endHandle a s o r = .ok (m, ps)) :
    ∃ n qs, endHandle b s o r = .ok (n, qs) ∧ Re u d m n ∧
      ps.filter (keepsOwed u d) = qs.filter (keepsOwed u d) := by
  obtain ⟨ob, ho, pos⟩ := endHandle_pos ok
  rw [endHandle_shape ho pos] at ok
  cases ok
  rw [outstanding_some ho] at enough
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
    endHandles a s os = .ok (m, ps) → ∀ x, m.outstanding x + os.count x = a.outstanding x ∧
      Reachability.due ps x = lifeOwed (os.count x) (a.outstanding x) := by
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
    (∀ x, u x ≠ d x → d x + os.count x ≤ a.outstanding x + u x) →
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

theorem complete_count {os : List ObjId} : ∀ {a : Machine P} {ps : List Pending},
    completeStatement a s os = .ok (m, ps) → ∀ x, m.outstanding x + os.count x = a.outstanding x ∧
      Reachability.due ps x = lifeOwed (os.count x) (a.outstanding x) := by
  induction os with
  | nil =>
    intro a ps ok x
    cases ok
    exact ⟨rfl, by simp [Reachability.due, lifeOwed]⟩
  | cons o os ih =>
    intro a ps ok x
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i n p first
      split at ok
      · cases ok
      · rename_i k q rest
        cases ok
        have one := endHandle_count first x
        rw [HandleCount.outstanding_emit] at one
        have more := ih rest x
        have split : (o :: os).count x = [o].count x + os.count x := by
          rw [← List.count_append]; rfl
        rw [Reachability.due_append, one.2, more.2, split]
        refine ⟨by omega, ?_⟩
        simp only [lifeOwed]
        repeat' split
        all_goals omega

theorem Re.complete {os : List ObjId} : ∀ {a b : Machine P} {ps : List Pending}, Re u d a b →
    (∀ x, u x ≠ d x → d x + os.count x ≤ a.outstanding x + u x) →
    completeStatement a s os = .ok (m, ps) →
    ∃ n qs, completeStatement b s os = .ok (n, qs) ∧ Re u d m n ∧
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
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i n p first
      split at ok
      · cases ok
      · rename_i k q rest
        cases ok
        obtain ⟨n', p', first', hn, fp⟩ := (h.emit s [.atomicEnd o]).endOne (fun e => by
          have := enough o e
          rw [List.count_cons_self] at this
          rw [HandleCount.outstanding_emit]
          omega) first
        obtain ⟨k', q', rest', hk, fq⟩ := ih hn (fun x e => by
          have := enough x e
          rw [split] at this
          have := (endHandle_count first x).1
          rw [HandleCount.outstanding_emit] at this
          omega) rest
        refine ⟨k', p' ++ q', ?_, hk, by rw [List.filter_append, List.filter_append, fp, fq]⟩
        rw [completeStatement]
        simp only [first', rest']

/-- An operation that ends the handles of `os`, from `a` to `x` and from the
recounted `b` to `y`: what each queues, and that the second is defined where
the new counts cover the ends. -/
def Works (u d : ObjId → Nat) (a b : Machine P) (os : List ObjId)
    (x y : Except String (Machine P × List Pending)) : Prop :=
  ∀ m ps, x = .ok (m, ps) → (∀ z, Reachability.due ps z = lifeOwed (os.count z) (a.outstanding z)) ∧
    ((∀ z, u z ≠ d z → d z + os.count z ≤ a.outstanding z + u z) → Fine u d a →
      ∃ n qs, y = .ok (n, qs) ∧ Re u d m n ∧ ps.filter (keepsOwed u d) = qs.filter (keepsOwed u d) ∧
        ∀ z, Reachability.due qs z = lifeOwed (os.count z) (b.outstanding z))

theorem works_complete (h : Re u d a b) (os : List ObjId) :
    Works u d a b os (completeStatement a s os) (completeStatement b s os) := by
  intro m ps ok
  refine ⟨fun z => (complete_count ok z).2, fun enough _ => ?_⟩
  obtain ⟨n, qs, ok', hn, f⟩ := h.complete enough ok
  exact ⟨n, qs, ok', hn, f, fun z => (complete_count ok' z).2⟩

theorem works_close (h : Re u d a b) {hs : List ObjId} {p q : Place} {ps : List Pending}
    (ok : Kernel.close a s hs p q = .ok (m, ps)) : ∃ o, a.store.get? p = some (.owned (.handle o)) ∧
      Works u d a b [o] (Kernel.close a s hs p q) (Kernel.close b s hs p q) := by
  have copy := ok
  simp only [Kernel.close] at copy
  split at copy
  · rename_i o t may room there put
    refine ⟨o, there, ?_⟩
    simp only [Kernel.close, h.store, may, room, there, put]
    intro m ps ok
    have old : ∀ (c : Machine P) z, (({ c with store := t } : Machine P).emit s
        [.access { kind := .consume, place := p }, .close o]).outstanding z = c.outstanding z := fun c z => by
      rw [HandleCount.outstanding_emit]
      exact outstanding_same rfl z
    refine ⟨fun z => by rw [(endHandle_count ok z).2, old], fun enough fine => ?_⟩
    obtain ⟨n, qs, ok', hn, f⟩ := ((h.withStore t).emit s _).endOne (fun e => by
      rw [old]
      exact (fine o e).2) ok
    exact ⟨n, qs, ok', hn, f, fun z => by rw [(endHandle_count ok' z).2, old]⟩
  · cases copy
  · cases copy

/-- The handles a release of place `p` ends. -/
def releasedAt (t : Store) (w : Owned → List ObjId) (p : Place) : List ObjId :=
  match t.get? p with
  | some (.owned v) => w v
  | _ => []

theorem works_release (h : Re u d a b) (w : Owned → List ObjId) (p : Place) :
    Works u d a b (releasedAt a.store w p) (Kernel.release w a s p) (Kernel.release w b s p) := by
  intro m ps ok
  have zero : ∀ (c : Machine P) z, Reachability.due [] z = lifeOwed (([] : List ObjId).count z) (c.outstanding z) :=
    fun c z => by simp [Reachability.due, lifeOwed]
  simp only [Kernel.release] at ok
  simp only [Kernel.release, h.store]
  split at ok
  · rename_i v t there put
    have out : releasedAt a.store w p = match (some v : Option Held) with
        | some (.owned v) => w v
        | _ => [] := by rw [releasedAt, there]; rfl
    have he := (h.withStore t).emit s [.access { kind := .consume, place := p }]
    try simp only [there, put]
    cases v with
    | ref => cases ok; rw [out]; exact ⟨zero a, fun _ _ => ⟨_, _, rfl, he, rfl, zero b⟩⟩
    | range => cases ok; rw [out]; exact ⟨zero a, fun _ _ => ⟨_, _, rfl, he, rfl, zero b⟩⟩
    | owned v =>
      rw [out]
      dsimp only at ok ⊢
      by_cases free : (v.allocations == 0) = true
      · rw [ite_eq_left free] at ok ⊢
        have old : ∀ (c : Machine P) z, (({ c with store := t } : Machine P).emit s
            [.access { kind := .consume, place := p }]).outstanding z = c.outstanding z := fun c z => by
          rw [HandleCount.outstanding_emit]
          exact outstanding_same rfl z
        refine ⟨fun z => by rw [(endHandles_count ok z).2, old], fun enough _ => ?_⟩
        obtain ⟨n, qs, ok', hn, f⟩ := he.endMany (fun z e => by rw [old]; exact enough z e) ok
        exact ⟨n, qs, ok', hn, f, fun z => by rw [(endHandles_count ok' z).2, old]⟩
      · rw [ite_eq_right free] at ok ⊢
        have old : ∀ (c : Machine P) z, ((({ c with store := t } : Machine P).emit s
            [.access { kind := .consume, place := p }]).emit s [.free v.allocations]).outstanding z =
              c.outstanding z := fun c z => by
          rw [HandleCount.outstanding_emit, HandleCount.outstanding_emit]
          exact outstanding_same rfl z
        refine ⟨fun z => by rw [(endHandles_count ok z).2, old], fun enough _ => ?_⟩
        obtain ⟨n, qs, ok', hn, f⟩ := (he.emit s [.free v.allocations]).endMany
          (fun z e => by rw [old]; exact enough z e) ok
        exact ⟨n, qs, ok', hn, f, fun z => by rw [(endHandles_count ok' z).2, old]⟩
  · cases ok

/-! ## A step's result -/

/-- No effect of the list is the end of a handle. -/
def NoEnds (es : List Effect) : Prop := ∀ x, es.count (.handleEnd x) = 0

theorem NoEnds.append {es fs : List Effect} (h : NoEnds es) (g : NoEnds fs) : NoEnds (es ++ fs) :=
  fun x => by rw [List.count_append, h x, g x]

theorem noHost : NoEnds [.host] := fun x => by simp
theorem noShared : NoEnds [.shared] := fun x => by simp
theorem noEnding : NoEnds [.host, .ending] := fun x => by simp
theorem noExit : NoEnds [.host, .host, .ending] := fun x => by simp
theorem noNone : NoEnds [] := fun _ => rfl

variable {cnt : ObjId → Nat}

/-- The new counts cover the ends of handles among the effects `es`. -/
def Covers (u d cnt : ObjId → Nat) (es : List Effect) : Prop :=
  ∀ x, u x ≠ d x → d x + es.count (.handleEnd x) ≤ cnt x + u x

/-- Where the first is a step the new counts cover, the second is the same
step recounted. -/
def Goes (u d cnt : ObjId → Nat) (s : StrandId) : StrandStep P → StrandStep P → Prop
  | .next k es, y => Covers u d cnt es →
    ∃ k', y = .next k' es ∧ Recounted u d cnt (fun x => es.count (.handleEnd x)) s k k'
  | _, _ => True

theorem goes_intro {k : Machine P} {es : List Effect} {y : StrandStep P}
    (h : Covers u d cnt es →
      ∃ k', y = .next k' es ∧ Recounted u d cnt (fun x => es.count (.handleEnd x)) s k k') :
    Goes u d cnt s (.next k es) y := h

theorem goes_stop {x : Stop} {y : StrandStep P} : Goes u d cnt s (.stop x) y := True.intro

theorem Re.next (h : Re u d a b) {es : List Effect} (no : NoEnds es) :
    Goes u d cnt s (.next a es) (.next b es) := goes_intro fun _ => ⟨b, rfl, .same h no⟩

theorem Re.install (h : Re u d a b) {x y : Strand P} {es : List Effect} (no : NoEnds es) (hs : y = x) :
    Goes u d cnt s (.next (a.setStrand x) es) (.next (b.setStrand y) es) := by
  rw [hs]
  exact (h.set x).next no

theorem Re.outstanding (h : Re u d a b) {x : ObjId} (pos : 0 < a.outstanding x) :
    b.outstanding x = a.outstanding x + u x - d x := by
  unfold Machine.outstanding at pos ⊢
  rw [h.obj]
  cases ho : a.obj? x with
  | none => simp [ho] at pos
  | some ob => rfl

/-- What an operation that ends handles queues, for the step it is in. -/
theorem Works.goes {os : List ObjId} {x y : Except String (Machine P × List Pending)}
    (w : Works u d a b os x y) (h : Re u d a b) (fine : Fine u d a) (same : ∀ z, a.outstanding z = cnt z)
    {es : List Effect} (ends : ∀ z, es.count (.handleEnd z) = os.count z) {ps : List Pending}
    (ok : x = .ok (m, ps)) (cover : Covers u d cnt es) :
    ∃ n qs, y = .ok (n, qs) ∧ Re u d m n ∧
      OwedApart u d cnt (fun z => es.count (.handleEnd z)) ps qs := by
  obtain ⟨left, right⟩ := w m ps ok
  obtain ⟨n, qs, ok', hn, f, due⟩ := right (fun z e => by
    have := cover z e
    rw [ends, ← same] at this
    exact this) fine
  refine ⟨n, qs, ok', hn, f, fun z e => ⟨?_, ?_⟩⟩
  · show _ = lifeOwed (es.count (.handleEnd z)) (cnt z)
    rw [left, ends, same]
  · show _ = lifeOwed (es.count (.handleEnd z)) (cnt z + u z - d z)
    rw [due, ends, h.outstanding (fine z e).1, same]

theorem count_ends (os : List ObjId) (z : ObjId) : (os.map Effect.handleEnd).count (.handleEnd z) = os.count z := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases e : o = z <;> simp [e]

/-! ## The control of a row -/

theorem Re.waiting (h : Re u d a b) (ids : List StrandId) : waitingAtJoin b ids = waitingAtJoin a ids := by
  simp only [waitingAtJoin, h.strand?]

set_option maxHeartbeats 2000000 in
theorem Re.control (h : Re u d a b) (fine : Fine u d a) (same : ∀ z, a.outstanding z = cnt z)
    (fresh : ∀ o, u (o, (a.counts o).creations) = d (o, (a.counts o).creations))
    (env : Env) (st : Strand P) (f : Frame P)
    (fs : List (Frame P)) (ctl : Control P) (xs : List Access) {es : List Effect} (no : NoEnds es) :
    Goes u d cnt st.id (applyControl env a st f fs ctl xs es) (applyControl env b st f fs ctl xs es) := by
  cases ctl with
  | goto => exact h.install no rfl
  | call =>
    simp only [applyControl, h.store, h.counts]
    exact (((h.withStore _).emit _ _).setCounts _ _).install no rfl
  | ret results =>
    cases fs with
    | nil =>
      simp only [applyControl, h.store, List.isEmpty_nil, Bool.and_true, ↓reduceIte]
      repeat' split
      all_goals first
        | exact goes_stop
        | exact (((h.withStore a.store).finish _).emit _ _).next (no.append noEnding)
        | exact (h.lastReturn _ _).install no rfl
        | exact h.install no rfl
        | (rename_i hx _ _ hy; exact ((h.write _ _ _ _).ok_ok hx hy).install no rfl)
        | (rename_i hx _ _ hy; exact ((h.write _ _ _ _).ok_error hx hy).elim)
    | cons g rest =>
      have he := h.emitActivationEnd st.id f.act
      have hd := he.dropActivations [f.act]
      simp only [applyControl, h.store, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first
        | exact goes_stop
        | (rename_i hx _ _ hy; exact ((hd.writePairs _ _ _).ok_ok hx hy).install no rfl)
        | (rename_i hx _ _ hy; exact ((hd.writePairs _ _ _).ok_error hx hy).elim)
  | tail entry args rel =>
    simp only [applyControl, h.store, h.counts]
    repeat' split
    all_goals first
      | exact goes_stop
      | exact (((h.withStore _).emit _ _).setCounts _ _).install no rfl
  | start =>
    simp only [applyControl, h.store, h.counts]
    exact ((((h.withStore _).push _).setCounts _ _).emit _ _).install no rfl
  | join => exact h.install no rfl
  | joinOne p =>
    simp only [applyControl, h.strand?]
    split
    · exact h.install no rfl
    · exact goes_stop
  | overlap ms cs =>
    let c := a.counts f.origin
    have hc := h.setCounts f.origin { c with sites := c.sites + 1 }
    simp only [applyControl, h.counts]
    split
    · obtain ⟨hp, hi⟩ := start hc st.id f.origin c.sites cs st.reach 0 ms
      refine (hp.noteLaunch _ _ _).install no ?_
      rw [hi]
    · obtain ⟨hp, hi⟩ := inOrder hc f.origin c.sites 0 ms
      rw [hi]
      exact ((hp.emit _ _).noteLaunch _ _ _).install no rfl
  | create kind w v p =>
    simp only [applyControl, h.counts]
    rcases (h.create st.id st.writes (fresh f.origin) kind w v (st.reached p)).out with
      ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact goes_stop
    · exact (he.setCounts _ _).install no rfl
  | share o p =>
    simp only [applyControl]
    cases hl : Kernel.share a st.id st.writes o (st.reached p) with
    | error => exact goes_stop
    | ok m =>
      obtain ⟨n, hr, he⟩ := h.share fine hl
      simp only [hr]
      exact he.install no rfl
  | close p q next =>
    simp only [applyControl, h.store]
    cases hl : Kernel.close a st.id st.writes (st.reached p) (st.reached q) with
    | error => exact goes_stop
    | ok r =>
      obtain ⟨m, ps⟩ := r
      obtain ⟨o, there, w⟩ := works_close h hl
      simp only [there]
      refine goes_intro fun cover => ?_
      obtain ⟨n, qs, hr, hn, apart⟩ := w.goes h fine same (fun z => by
        rw [List.count_append, no z, List.count_cons, List.count_cons, List.count_nil, List.count_cons,
          List.count_nil]
        by_cases e : o = z <;> simp [e]) hl cover
      simp only [hr]
      refine ⟨_, rfl, .queued m { st with frames := { f with point := next } :: fs } ps qs st.pending rfl rfl ?_
        apart⟩
      obtain rfl := hn
      rfl
  | scopeExit =>
    simp only [applyControl]
    split
    · split
      · exact h.install no rfl
      · exact (h.emit _ _).install no rfl
    · exact goes_stop
  | atomicBegin o hd =>
    simp only [applyControl]
    split
    · exact goes_stop
    · cases hl : beginStatements a st.id (hd.held o) with
      | error => exact goes_stop
      | ok m =>
        obtain ⟨n, hr, he⟩ := h.beginAll fine hl
        simp only [hr]
        exact he.install no rfl
  | atomicEnd next =>
    simp only [applyControl]
    cases hl : completeStatement a st.id st.holding with
    | error => exact goes_stop
    | ok r =>
      obtain ⟨m, ps⟩ := r
      refine goes_intro fun cover => ?_
      obtain ⟨n, qs, hr, hn, apart⟩ := (works_complete h st.holding).goes h fine same (fun z => by
        rw [List.count_append, no z, count_ends, Nat.zero_add]) hl cover
      simp only [hr]
      refine ⟨_, rfl, .queued m
        { st with holding := [], readOnly := false, frames := { f with point := next } :: fs }
        ps qs st.pending rfl rfl ?_ apart⟩
      obtain rfl := hn
      rfl
  | host fn args waits p ws next =>
    have hc := h.setCounts f.origin
      { a.counts f.origin with hostCalls := (a.counts f.origin).hostCalls + 1 }
    simp only [applyControl, h.counts]
    split
    · split
      · exact goes_stop
      · exact (hc.emit _ _).install (no.append noHost) rfl
    · rcases ((hc.emit st.id [.hostNow fn args (a.counts f.origin).hostCalls
          (env.inputs.hostOutcome f.origin (a.counts f.origin).hostCalls)
          (((ws.map st.reached).zip (env.inputs.hostWrites f.origin (a.counts f.origin).hostCalls)).map Prod.snd)
          xs]).writePairs st.id st.writes
          ((ws.map st.reached).zip (env.inputs.hostWrites f.origin (a.counts f.origin).hostCalls))).out with
        ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
      · exact goes_stop
      · rcases (he.write st.id st.writes (st.reached p)
          (env.inputs.hostOutcome f.origin (a.counts f.origin).hostCalls)).out with
          ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
        · exact goes_stop
        · exact he.install (no.append noHost) rfl
  | input p =>
    simp only [applyControl, h.counts]
    rcases (h.write st.id st.writes (st.reached p)
      (env.inputs.inputValue f.origin (a.counts f.origin).inputs)).out with
      ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact goes_stop
    · exact (he.setCounts _ _).install no rfl
  | endExecution fn args status _ =>
    simp only [applyControl, h.counts]
    split
    · exact goes_stop
    · exact (((h.finish _).emit _ _).setCounts _ _).next (no.append noExit)

theorem noAccesses (xs : List Access) : NoEnds (xs.map fun _ => Effect.shared) := by
  induction xs with
  | nil => exact noNone
  | cons x xs ih => exact noShared.append ih

theorem Fine.same (h : Fine u d a) (eq : ∀ z, b.outstanding z = a.outstanding z) : Fine u d b := by
  intro o e
  rw [eq]
  exact h o e

theorem emit_counts (a : Machine P) (s : StrandId) (ks : List EvKind) (o : StrandId) :
    (a.emit s ks).counts o = a.counts o := by
  unfold Machine.emit
  split <;> rfl

theorem Re.row [Code C P] (h : Re u d a b) (fine : Fine u d a) (same : ∀ z, a.outstanding z = cnt z)
    (fresh : ∀ o, u (o, (a.counts o).creations) = d (o, (a.counts o).creations)) (c : C) (env : Env)
    (st : Strand P) : Goes u d cnt st.id (rowStep c env a st) (rowStep c env b st) := by
  simp only [rowStep, h.store]
  split
  · exact goes_stop
  · rename_i f fs _
    split
    · exact goes_stop
    · rename_i t evs ctl _
      have same_ : rowStamp c b t st f fs ctl = rowStamp c a t st f fs ctl := by
        obtain rfl := h
        rfl
      rw [same_]
      have count : ∀ z, (((({ a with store := t } : Machine P).emit st.id
          ((rowStamp c a t st f fs ctl).kinds evs)).noteClaims
          (RowEvent.accesses evs)).outstanding z) = a.outstanding z := fun z => by
        rw [outstanding_claims, HandleCount.outstanding_emit]
        exact outstanding_same rfl z
      refine (((h.withStore t).emit st.id ((rowStamp c a t st f fs ctl).kinds evs)).claims
        (RowEvent.accesses evs)).control (fine.same count) (fun z => (count z).trans (same z)) (fun o => ?_) env
        (windowStrand st fs ctl (windowBoundary c a.store t st f fs ctl)) _ _ ctl _ (noAccesses _)
      rw [Strands.noteClaims_counts, emit_counts]
      exact fresh o

theorem Re.pending (h : Re u d a b) (fine : Fine u d a) (same : ∀ z, a.outstanding z = cnt z)
    (st : Strand P) (p : Pending) : Goes u d cnt st.id (pendingStep a st p) (pendingStep b st p) := by
  cases p with
  | release p w =>
    simp only [pendingStep, h.store]
    cases hl : Kernel.release w a st.id p with
    | error => exact goes_stop
    | ok r =>
      obtain ⟨m, ps⟩ := r
      refine goes_intro fun cover => ?_
      obtain ⟨n, qs, hr, hn, apart⟩ := (works_release h w p).goes h fine same (fun z => by
        unfold releasedAt
        cases a.store.get? p with
        | none => rfl
        | some v => cases v <;> first | exact count_ends _ z | rfl) hl cover
      simp only [hr]
      refine ⟨_, rfl, .queued m st ps qs st.pending rfl rfl ?_ apart⟩
      obtain rfl := hn
      rfl
  | endOfLife o r =>
    simp only [pendingStep]
    cases hl : endOfLife a st.id o r with
    | error => exact goes_stop
    | ok r =>
      obtain ⟨m, ps⟩ := r
      obtain ⟨n, hr, he⟩ := h.life st.id o _ hl
      simp only [hr]
      exact he.install noNone rfl
  | drop act =>
    have he := h.emitActivationEnd st.id act
    simp only [pendingStep, h.store]
    split
    · exact goes_stop
    · exact (he.dropActivations [act]).install noNone rfl

theorem Re.atomic (h : Re u d a b) (st : Strand P) (o : ObjId) (hd : Atomic)
    (seen : List (Held × Nat)) (p : P) :
    Goes u d cnt st.id (atomicStep a st o hd seen p) (atomicStep b st o hd seen p) := by
  have claims : ∀ w, (b.obj? w).map (·.claims) = (a.obj? w).map (·.claims) :=
    h.objView (·.claims) fun _ _ _ => rfl
  have changed : ∀ n w, (b.obj? w).map (·.claims != n) = (a.obj? w).map (·.claims != n) :=
    fun n => h.objView (·.claims != n) fun _ _ _ => rfl
  simp only [atomicStep, h.store, h.strands, claims, changed]
  split
  · split
    · exact (h.emit _ _).install noShared rfl
    · exact goes_stop
  · split
    · exact goes_stop
    · split
      · exact goes_stop
      · exact (h.emit _ _).install noShared rfl
      · split
        · exact h.install noNone rfl
        · exact goes_stop

/-! ## A strand and its turn -/

set_option maxHeartbeats 1000000 in
theorem Re.step [Code C P] (h : Re u d a b) (fine : Fine u d a) (same : ∀ z, a.outstanding z = cnt z)
    (fresh : ∀ o, u (o, (a.counts o).creations) = d (o, (a.counts o).creations)) (c : C) (env : Env)
    (s : StrandId) : Goes u d cnt s (stepStrand c env a s) (stepStrand c env b s) := by
  have ex : b.exhausted env = a.exhausted env := by simp only [Machine.exhausted, h.strands]
  simp only [stepStrand, h.ended, h.strand?, ex, h.waiting]
  split
  · exact goes_stop
  · split
    · exact True.intro
    · rename_i st hs
      have id : st.id = s := by simpa using List.find?_some hs
      subst id
      split
      · exact True.intro
      · split
        · exact goes_stop
        · split
          · rename_i p rest _
            exact h.pending fine same { st with steps := st.steps + 1, pending := rest } p
          · split
            · exact h.row fine same fresh c env { st with steps := st.steps + 1 }
            · rename_i ids cs p _
              split
              · exact goes_stop
              · rcases (reduceAll (h.emit st.id (ids.map EvKind.join)) st.id
                    ({ st with steps := st.steps + 1 } : Strand P).reach (ids.map fun i => (i, 0)) 0 cs).out with
                  ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩
                · simp only [hl]
                  exact goes_stop
                · simp only [hl, hr]
                  rcases (results he st.id ({ st with steps := st.steps + 1 } : Strand P).reach ids).out with
                    ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩
                  · simp only [hl]
                    exact goes_stop
                  · simp only [hl, hr]
                    exact ((he.emitActivationEnds st.id (ids.map fun i => (i, 0))).dropActivations _).install
                      noNone rfl
            · rename_i call dest _ p produced _
              split
              · exact goes_stop
              · rename_i v _
                rcases ((h.emit st.id [.hostResume call]).write st.id st.writes (st.reached dest) v).out with
                  ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩
                · erw [hl]
                  exact goes_stop
                · erw [hl, hr]
                  exact he.install noHost rfl
            · exact h.atomic { st with steps := st.steps + 1 } _ _ _ _

theorem Re.turn (h : Re u d a b) (env : Env) (s : StrandId) (es : List Effect) :
    stepInTurn env b s es = stepInTurn env a s es := by
  have one : ∀ k e, inTurn env b s k e = inTurn env a s k e := by
    intro k e
    cases e with
    | handleEnd o =>
      simp only [inTurn, h.origin, h.obj]
      cases a.obj? o <;> rfl
    | _ => obtain rfl := h; rfl
  simp only [stepInTurn, one]

theorem Recounted.commit {ends : ObjId → Nat} {k k' : Machine P} (h : Recounted u d cnt ends s k k')
    (es : List Effect) : Recounted u d cnt ends s (Kernel.commit k es) (Kernel.commit k' es) := by
  cases h with
  | same eq none =>
    subst eq
    exact .same rfl none
  | queued m st ps qs rest id left right apart =>
    subst left right
    exact .queued (Kernel.commit m es) st ps qs rest id rfl rfl apart

theorem Re.produce (h : Re u d a b) (s : StrandId) (hs : List ObjId) (k : Nat) (v : Held)
    (ws : List (Place × Held)) : Write u d (Kernel.produce a s hs k v ws) (Kernel.produce b s hs k v ws) := by
  simp only [Kernel.produce, h.size]
  rcases ((h.emit s [.hostProduce k v (ws.map Prod.snd)]).writePairs s hs ws).out with
    ⟨_, _, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> rw [hl, hr]
  · exact .error _ _
  · exact .ok (he.mark _)

theorem Re.produceStep (h : Re u d a b) {env : Env} (ok : Kernel.produceStep env a s = some m) :
    ∃ n, Kernel.produceStep env b s = some n ∧ Re u d m n := by
  simp only [Kernel.produceStep, h.strand?, h.turn] at ok ⊢
  split at ok
  · cases ok
  · split at ok
    · rename_i k p ws next _
      split at ok
      · rename_i go
        rw [ite_eq_left go]
        split at ok
        · rename_i made
          cases ok
          rcases (h.produce s _ k (env.inputs.hostOutcome _ k)
            ((ws.map _).zip (env.inputs.hostWrites _ k))).out with ⟨_, _, hl, _⟩ | ⟨_, _, he, hl, hr⟩
          · rw [hl] at made
            cases made
          · rw [hl] at made
            cases made
            simp only [hr]
            exact ⟨_, rfl, (he.set _).commit _⟩
        · cases ok
      · cases ok
    · cases ok

theorem terminateStep_recount {env : Env} (ok : terminateStep env a = some m) :
    terminateStep env (a.recount u d) = some (m.recount u d) := by
  unfold terminateStep at ok ⊢
  split at ok
  · split at ok
    · rename_i le
      have le' : _ ≤ (a.recount u d).hostDone := le
      rw [ite_eq_left le']
      cases ok
      rfl
    · cases ok
  · cases ok

/-- The ends of handles among a step's events are those among its effects. -/
theorem stepEnds_of {k : Machine P} {es : List Effect} (t : StepCounts.Tally s a k es) (x : ObjId) :
    stepEnds a k x = es.count (.handleEnd x) := by
  obtain ⟨new, tr, f, _⟩ := t.events
  have own : Effect.inner ∉ new.flatMap fun e => StepCounts.effectsOf e.kind := by
    rw [f]
    exact t.own
  rw [stepEnds, StepCounts.stepEvents_append tr, ← f]
  exact StepCounts.events_count own (x := .handleEnd x) (by simp)

end HandleCounts

open HandleCounts in
theorem stepsIgnoreHandleCounts : StepsIgnoreHandleCounts := by
  intro C P _ c env n k s u d hr numbered step cover
  have h : Re u d n (n.recount u d) := rfl
  have fine : Fine u d n := fun o e => ⟨(cover o e).1, (cover o e).2.1⟩
  have fresh : ∀ o, u (o, (n.counts o).creations) = d (o, (n.counts o).creations) := by
    intro o
    refine Classical.byContradiction fun ne => ?_
    have pos := (fine _ ne).1
    unfold Machine.outstanding Machine.obj? at pos
    cases hf : n.objects.find? (·.1 == (o, (n.counts o).creations)) with
    | none => simp [hf] at pos
    | some x =>
      have low := numbered x (List.mem_of_find?_eq_some hf)
      have eq : x.1 = (o, (n.counts o).creations) := by simpa using List.find?_some hf
      rw [eq] at low
      exact Nat.lt_irrefl _ low
  cases s with
  | strand s =>
    simp only [stepAt, stepBy] at step ⊢
    cases raw : stepStrand c env n s with
    | next k₀ es =>
      rw [raw] at step
      dsimp only at step
      split at step
      · rename_i turn
        cases step
        have t := StepCounts.strandTally hr raw
        have ends : ∀ x, stepEnds n (commit k₀ es) x = es.count (.handleEnd x) :=
          fun x => (show stepEnds n (commit k₀ es) x = stepEnds n k₀ x from rfl).trans (stepEnds_of t x)
        have go := h.step (cnt := n.outstanding) fine (fun _ => rfl) fresh c env s
        rw [raw] at go
        obtain ⟨k', hk, rec⟩ := go fun x e => by
          have := (cover x e).2.2
          rwa [ends] at this
        rw [hk]
        dsimp only
        rw [h.turn, ite_eq_left turn]
        refine ⟨_, rfl, ?_⟩
        rw [show stepEnds n (commit k₀ es) = fun x => es.count (.handleEnd x) from funext ends]
        exact Recounted.commit rec es
      · cases step
    | _ => rw [raw] at step; cases step
  | host s =>
    simp only [stepAt] at step ⊢
    split at step
    · rename_i may
      rw [ite_eq_left (show (n.recount u d).hostMay env = true from may)]
      obtain ⟨k', hk, re⟩ := h.produceStep step
      obtain ⟨b, rfl, t⟩ := StepCounts.produceTally hr step
      refine ⟨k', hk, .same re fun x => ?_⟩
      have := stepEnds_of t x
      rw [show stepEnds n (commit b [.host]) x = stepEnds n b x from rfl, this]
      exact noHost x
    · cases step
  | terminate =>
    simp only [stepAt] at step ⊢
    split at step
    · rename_i may
      rw [ite_eq_left (show (n.recount u d).hostMay env = true from may)]
      refine ⟨_, terminateStep_recount step, .same rfl fun x => ?_⟩
      obtain ⟨status, tr, _⟩ := StepCounts.terminated hr step
      rw [stepEnds, StepCounts.stepEvents_append tr]
      rfl
    · cases step

end Kernel
