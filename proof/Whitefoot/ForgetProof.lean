import Whitefoot.Forget

/-!
# A step respects forgetting

Compare the two machines at each operation of a step. Their traces may
differ between host events and the step counts in their strand lists may
differ. All reads except exhaustion agree, including a lookup of a strand
up to its step count. An operation returning an error gives the same error
on both sides. An operation returning a machine gives machines that still
agree, with the same pending work, member identities, frames or effects.
-/

namespace Kernel
namespace ForgetProof

variable {C P : Type} {a b : Machine P}

private def Agree (a b : Machine P) : Prop := a.forget = b.forget

private theorem Agree.view {α : Type} (h : Agree a b) (f : Machine P → α) :
    f a.forget = f b.forget := congrArg f h

private theorem Agree.store (h : Agree a b) : a.store = b.store :=
  h.view Machine.store

private theorem Agree.obj (h : Agree a b) (o : ObjId) : a.obj? o = b.obj? o :=
  h.view (fun m : Machine P => m.obj? o)

private theorem Agree.walk (h : Agree a b) (o : ObjId) : a.walk? o = b.walk? o :=
  h.view (fun m : Machine P => m.walk? o)

private theorem Agree.counts (h : Agree a b) (s : StrandId) : a.counts s = b.counts s :=
  h.view (fun m : Machine P => m.counts s)

private inductive Lookup : Option (Strand P) → Option (Strand P) → Prop
  | absent : Lookup none none
  | found (st : Strand P) (k : Nat) : Lookup (some { st with steps := k }) (some st)

private theorem Lookup.out {x y : Option (Strand P)} (p : Lookup x y) :
    (x = none ∧ y = none) ∨ ∃ (st : Strand P) (k : Nat), x = some { st with steps := k } ∧ y = some st := by
  cases p with
  | absent => exact .inl ⟨rfl, rfl⟩
  | found st k => exact .inr ⟨st, k, rfl, rfl⟩

private theorem Agree.lookup (h : Agree a b) (s : StrandId) :
    Lookup (a.strand? s) (b.strand? s) := by
  have he := h.view (fun m : Machine P => m.strand? s)
  rw [Machine.forget_strand?, Machine.forget_strand?] at he
  cases ha : a.strand? s with
  | none =>
    cases hb : b.strand? s with
    | none => exact .absent
    | some => simp [ha, hb] at he
  | some x =>
    cases hb : b.strand? s with
    | none => simp [ha, hb] at he
    | some y =>
      simp only [ha, hb, Option.map_some, Option.some.injEq] at he
      have hx : x = { y with steps := x.steps } :=
        congrArg (fun z : Strand P => { z with steps := x.steps }) he
      rw [hx]
      exact .found y x.steps

private theorem Agree.origin (h : Agree a b) (s : StrandId) : a.originOf s = b.originOf s := by
  unfold Machine.originOf
  rcases (h.lookup s).out with ⟨ha, hb⟩ | ⟨_, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

private theorem Agree.withStore (h : Agree a b) (t : Store) :
    Agree { a with store := t } { b with store := t } :=
  h.view (fun m => ({ m with store := t } : Machine P))

private theorem Agree.finish (h : Agree a b) (v : Held) :
    Agree { a with ended := some v } { b with ended := some v } :=
  h.view (fun m => ({ m with ended := some v } : Machine P))

private theorem Agree.setObj (h : Agree a b) (o : ObjId) (v : Obj) :
    Agree (a.setObj o v) (b.setObj o v) :=
  h.view (fun m : Machine P => m.setObj o v)

private theorem Agree.setCounts (h : Agree a b) (s : StrandId) (c : Counts) :
    Agree (a.setCounts s c) (b.setCounts s c) :=
  h.view (fun m : Machine P => m.setCounts s c)

private theorem Agree.push (h : Agree a b) (st : Strand P) :
    Agree { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] } := by
  have he := h.view (fun m => ({ m with strands := m.strands ++ [st.unstep] } : Machine P))
  simpa only [Agree, Machine.forget, List.map_append, List.map_cons, List.map_nil] using he

private theorem Agree.key (h : Agree a b) (x : StrandId × MemberKey) :
    Agree { a with members := a.members ++ [x] } { b with members := b.members ++ [x] } :=
  h.view (fun m => ({ m with members := m.members ++ [x] } : Machine P))

private theorem forget_set (m : Machine P) (st : Strand P) :
    (m.setStrand st).forget = m.forget.setStrand st.unstep := by
  have he : Strand.unstep ∘ (fun x : Strand P => if x.id == st.id then st else x) =
      (fun x : Strand P => if x.id == st.unstep.id then st.unstep else x) ∘ Strand.unstep := by
    funext x
    simp only [Function.comp_apply, Strand.unstep]
    by_cases h : (x.id == st.id) = true <;> simp [h]
  simp only [Machine.setStrand, Machine.forget, List.map_map, he]

private theorem Agree.set (h : Agree a b) {x y : Strand P} (hs : x.unstep = y.unstep) :
    Agree (a.setStrand x) (b.setStrand y) := by
  unfold Agree at *
  rw [forget_set, forget_set, h, hs]

private theorem Agree.append (h : Agree a b) (es : Array Event) :
    Agree { a with trace := a.trace ++ es } { b with trace := b.trace ++ es } := by
  have ht := h.view (fun m : Machine P => m.trace.toList)
  simp only [Machine.forget, history, List.toList_toArray] at ht
  have he := h.view (fun m => ({ m with trace := (history (b.trace ++ es)).toArray } : Machine P))
  simpa only [Agree, Machine.forget, history, Array.toList_append, List.filter_append, ht] using he

private theorem Agree.emit (h : Agree a b) (s : StrandId) (ks : List EvKind) :
    Agree (a.emit s ks) (b.emit s ks) := by
  have hn : Agree (a.noteBindings ks) (b.noteBindings ks) := h.view (·.noteBindings ks)
  have hr : a.record = b.record := h.view Machine.record
  simp only [Machine.emit, h.origin]
  by_cases ha : a.record = true
  · rw [ite_eq_left ha, ite_eq_left (hr.symm.trans ha)]
    exact hn.append _
  · rw [ite_eq_right ha, ite_eq_right (fun hb : b.record = true => ha (hr.trans hb))]
    exact hn

private theorem Agree.emitActivationEnds (h : Agree a b) (s : StrandId) (acts : List ActId) :
    Agree (a.emit s (acts.flatMap (activationEnd a))) (b.emit s (acts.flatMap (activationEnd b))) := by
  have hs : a.endedBindings = b.endedBindings := h.view Machine.endedBindings
  have same : activationEnd a = activationEnd b := by
    funext act
    simp only [activationEnd, h.store, hs]
  rw [same]
  exact h.emit s _

private theorem Agree.emitActivationEnd (h : Agree a b) (s : StrandId) (act : ActId) :
    Agree (a.emit s (activationEnd a act)) (b.emit s (activationEnd b act)) := by
  simpa using h.emitActivationEnds s [act]

private theorem Agree.dropActivations (h : Agree a b) (acts : List ActId) :
    Agree (a.dropActivations acts) (b.dropActivations acts) :=
  h.view (·.dropActivations acts)

private theorem Agree.lastReturn (h : Agree a b) (s : StrandId) (act : ActId) :
    Agree (a.lastReturn s act) (b.lastReturn s act) := by
  by_cases hc : act = (s, 0)
  · rw [Machine.lastReturn_first hc, Machine.lastReturn_first hc]
    exact h
  · rw [Machine.lastReturn_replaced hc, Machine.lastReturn_replaced hc]
    exact (h.emitActivationEnd s act).dropActivations [act]

private theorem Agree.claims (h : Agree a b) (xs : List Access) :
    Agree (a.noteClaims xs) (b.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [h.obj]
    split
    · split
      · exact h.setObj _ _
      · exact h
    · exact h

/-! ## Lifecycle operations -/

private inductive Write : Except String (Machine P) → Except String (Machine P) → Prop
  | error (e : String) : Write (.error e) (.error e)
  | ok {m n : Machine P} (h : Agree m n) : Write (.ok m) (.ok n)

private inductive Work : Except String (Machine P × List Pending) →
    Except String (Machine P × List Pending) → Prop
  | error (e : String) : Work (.error e) (.error e)
  | ok {m n : Machine P} (h : Agree m n) (ps : List Pending) : Work (.ok (m, ps)) (.ok (n, ps))

-- The operands at a use are expressions, such as the two calls of
-- endHandle. Give equations that rewrite both matches in their callers.
private theorem Write.out {x y : Except String (Machine P)} (p : Write x y) :
    (∃ e, x = .error e ∧ y = .error e) ∨
    ∃ m n, Agree m n ∧ x = .ok m ∧ y = .ok n := by
  cases p with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok h => exact .inr ⟨_, _, h, rfl, rfl⟩

private theorem Work.out {x y : Except String (Machine P × List Pending)} (p : Work x y) :
    (∃ e, x = .error e ∧ y = .error e) ∨
    ∃ m n ps, Agree m n ∧ x = .ok (m, ps) ∧ y = .ok (n, ps) := by
  cases p with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok h ps => exact .inr ⟨_, _, ps, h, rfl, rfl⟩

-- Where a step goes on from a write's result, the two results are split
-- one after the other. These close each of the four pairs.
private theorem Write.ok_ok {x y : Except String (Machine P)} (p : Write x y) {m n : Machine P}
    (hx : x = .ok m) (hy : y = .ok n) : Agree m n := by
  subst hx hy
  cases p with
  | ok h => exact h

private theorem Write.ok_error {x y : Except String (Machine P)} (p : Write x y) {m : Machine P}
    {e : String} (hx : x = .ok m) (hy : y = .error e) : False := by
  subst hx hy
  cases p

private theorem Write.error_ok {x y : Except String (Machine P)} (p : Write x y) {n : Machine P}
    {e : String} (hx : x = .error e) (hy : y = .ok n) : False := by
  subst hx hy
  cases p

private theorem Write.error_error {x y : Except String (Machine P)} (p : Write x y) {e e' : String}
    (hx : x = .error e) (hy : y = .error e') : e = e' := by
  subst hx hy
  cases p
  rfl

private theorem Agree.write (h : Agree a b) (s : StrandId) (hs : List ObjId) (d : Place) (v : Held) :
    Write (lifecycleWrite a s hs d v) (lifecycleWrite b s hs d v) := by
  simp only [lifecycleWrite, h.store]
  split
  · exact .ok ((h.withStore _).emit _ _)
  · exact .error _

private theorem Agree.writePairs (h : Agree a b) (s : StrandId) (hs : List ObjId)
    (ps : List (Place × Held)) : Write (writePairs a s hs ps) (writePairs b s hs ps) := by
  induction ps generalizing a b with
  | nil => exact .ok h
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    simp only [Kernel.writePairs]
    rcases (h.write s hs q v).out with ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · exact .error _
    · exact ih he

private theorem Agree.create (h : Agree a b) (s : StrandId) (hs : List ObjId) (o : ObjId)
    (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) :
    Write (Kernel.create a s hs o kind w v d) (Kernel.create b s hs o kind w v d) := by
  let add : Machine P → Machine P := fun m =>
    { m with store := m.store.setRoot (kind.root o) (some (.owned v)),
             objects := m.objects ++ [(o, { kind, handles := 1 })], walks := m.walks ++ [(o, w)] }
  have ha : Agree (add a) (add b) := h.view add
  exact (ha.emit s [.create o, .access { kind := .write, place := ⟨kind.root o, []⟩ }]).write
    s hs d (.owned (.handle o))

private theorem Agree.share (h : Agree a b) (s : StrandId) (hs : List ObjId) (o : ObjId) (d : Place) :
    Write (Kernel.share a s hs o d) (Kernel.share b s hs o d) := by
  simp only [Kernel.share, h.obj]
  split
  · split
    · exact ((h.setObj _ _).emit _ _).write _ _ _ _
    · exact .error _
  · exact .error _

private theorem Agree.beginAtomic (h : Agree a b) (s : StrandId) (o : ObjId) :
    Write (beginStatement a s o) (beginStatement b s o) := by
  simp only [beginStatement, h.obj]
  split
  · split
    · exact .ok ((h.setObj _ _).emit _ _)
    · exact .error _
  · exact .error _

private theorem Agree.endOne (h : Agree a b) (s : StrandId) (o : ObjId) (r : Option Place) :
    Work (endHandle a s o r) (endHandle b s o r) := by
  simp only [endHandle, h.obj]
  split
  · exact .error _
  · split
    · exact .error _
    · split <;> exact .ok ((h.setObj _ _).emit _ _) _

private theorem Agree.endMany (h : Agree a b) (s : StrandId) (os : List ObjId) :
    Work (endHandles a s os) (endHandles b s os) := by
  induction os generalizing a b with
  | nil => exact .ok h []
  | cons o os ih =>
    simp only [endHandles]
    rcases (h.endOne s o none).out with
      ⟨_, ha, hb⟩ | ⟨_, _, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · rcases (ih he).out with
        ⟨_, hm, hn⟩ | ⟨_, _, _, hg, hm, hn⟩ <;> simp only [hm, hn]
      · exact .error _
      · exact .ok hg _

private theorem Agree.complete (h : Agree a b) (s : StrandId) (os : List ObjId) :
    Work (completeStatement a s os) (completeStatement b s os) := by
  induction os generalizing a b with
  | nil => exact .ok h []
  | cons o os ih =>
    simp only [completeStatement]
    rcases ((h.emit s [.atomicEnd o]).endOne s o none).out with
      ⟨_, ha, hb⟩ | ⟨_, _, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · rcases (ih he).out with
        ⟨_, hm, hn⟩ | ⟨_, _, _, hg, hm, hn⟩ <;> simp only [hm, hn]
      · exact .error _
      · exact .ok hg _

private theorem Agree.life (h : Agree a b) (s : StrandId) (o : ObjId) (r : Option Place) :
    Work (endOfLife a s o r) (endOfLife b s o r) := by
  cases ho : b.obj? o with
  | none => simp only [endOfLife, h.obj, ho]; exact .error _
  | some ob =>
    have he := (h.setObj o { ob with live := false }).emit s [.endOfLife o r.isSome]
    simp only [endOfLife, h.obj, ho, he.store, he.walk]
    split
    · exact .error _
    · split
      · split
        · exact .ok he _
        · exact .error _
      · split
        · exact .error _
        · split
          · exact .error _
          · split
            · exact .error _
            · exact .ok ((he.withStore _).emit _ _) _

private theorem Agree.release (h : Agree a b) (w : Owned → List ObjId) (s : StrandId) (p : Place) :
    Work (Kernel.release w a s p) (Kernel.release w b s p) := by
  simp only [Kernel.release, h.store]
  split
  · split
    · exact .ok ((h.withStore _).emit _ _) []
    · exact .ok ((h.withStore _).emit _ _) []
    · apply Agree.endMany
      split
      · exact (h.withStore _).emit _ _
      · exact ((h.withStore _).emit _ _).emit _ _
  · exact .error _

private theorem Agree.close (h : Agree a b) (s : StrandId) (hs : List ObjId) (p d : Place) :
    Work (Kernel.close a s hs p d) (Kernel.close b s hs p d) := by
  simp only [Kernel.close, h.store]
  split
  · exact ((h.withStore _).emit _ _).endOne _ _ _
  · exact .error _
  · exact .error _

/-! ## Starting and joining members -/

private def Together {α : Type} (x y : Machine P × List α) : Prop :=
  Agree x.1 y.1 ∧ x.2 = y.2

private theorem Together.cons {α : Type} {x y : Machine P × List α} {v : α} (h : Together x y) :
    Together (x.1, v :: x.2) (y.1, v :: y.2) :=
  ⟨h.1, congrArg (List.cons v) h.2⟩

private theorem Agree.start (h : Agree a b) (s o : StrandId) (site : Nat) (cs : List Cell)
    (r : StrandReach) (i : Nat) (ms : List (P × List (String × Held))) :
    Together (startMembers a s o site cs r i ms) (startMembers b s o site cs r i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [startMembers, h.counts, h.store]
    apply Together.cons
    apply ih
    exact ((((h.withStore _).push _).key _).setCounts _ _).emit _ _

private theorem Agree.inOrder (h : Agree a b) (o : StrandId) (site i : Nat)
    (ms : List (P × List (String × Held))) :
    Together (inOrderMembers a o site i ms) (inOrderMembers b o site i ms) := by
  induction ms generalizing a b i with
  | nil => exact ⟨h, rfl⟩
  | cons m ms ih =>
    obtain ⟨entry, args⟩ := m
    simp only [inOrderMembers, h.counts, h.store]
    apply Together.cons
    apply ih
    exact ((h.withStore _).key _).setCounts _ _

private theorem Agree.reduce (h : Agree a b) (s : StrandId) (r : StrandReach)
    (acts : List ActId) (i : Nat) (c : Cell) :
    Write (reduceCell a s r acts i c) (reduceCell b s r acts i c) := by
  simp only [reduceCell, h.store]
  split
  · split
    · split
      · exact .error _
      · exact (h.emit _ _).write _ _ _ _
    · exact .error _
  · split
    · exact (h.emit _ _).write _ _ _ _
    · exact .ok (h.emit _ _)

private theorem Agree.reduceAll (h : Agree a b) (s : StrandId) (r : StrandReach)
    (acts : List ActId) (i : Nat) (cs : List Cell) :
    Write (reduceCells a s r acts i cs) (reduceCells b s r acts i cs) := by
  induction cs generalizing a b i with
  | nil => exact .ok h
  | cons c cs ih =>
    simp only [reduceCells]
    rcases (h.reduce s r acts i c).out with
      ⟨_, ha, hb⟩ | ⟨_, _, he, ha, hb⟩ <;> simp only [ha, hb]
    · exact .error _
    · apply ih; exact he

private theorem Agree.results (h : Agree a b) (s : StrandId) (r : StrandReach) (ids : List StrandId) :
    Write (joinResults a s r ids) (joinResults b s r ids) := by
  induction ids generalizing a b with
  | nil => exact .ok h
  | cons i ids ih =>
    simp only [joinResults]
    rcases (h.lookup i).out with ⟨ha, hb⟩ | ⟨x, k, ha, hb⟩ <;> simp only [ha, hb]
    · exact ih h
    · cases x.resultTo with
      | none => exact ih h
      | some d =>
        cases x.result with
        | none => exact .error _
        | some v =>
          rcases (h.write s r.writeHolding (d.redirectBy r.redirect) v).out with
            ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
          · exact .error _
          · exact ih he

private theorem Agree.waiting (h : Agree a b) (ids : List StrandId) :
    waitingAtJoin a ids = waitingAtJoin b ids := by
  unfold waitingAtJoin
  congr 1
  funext i
  rcases (h.lookup i).out with ⟨ha, hb⟩ | ⟨_, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

private theorem Agree.child (h : Agree a b) (ids : List StrandId) (d : Place) :
    (ids.find? fun i => match a.strand? i with
      | some x => x.resultTo == some d
      | none => false) =
    (ids.find? fun i => match b.strand? i with
      | some x => x.resultTo == some d
      | none => false) := by
  congr 1
  funext i
  rcases (h.lookup i).out with ⟨ha, hb⟩ | ⟨_, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

/-! ## The control of a row

The stepping strand may have any count on the left. In particular this
allows the increment from zero as well as the increment from the original
count in `stepStrand`. -/

private def Alike (x y : StrandStep P) : Prop :=
  x.map Machine.forget = y.map Machine.forget

private theorem Agree.next (h : Agree a b) (es : List Effect) :
    Alike (.next a es) (.next b es) :=
  h.view (fun m => StrandStep.next m es)

private theorem Agree.install (h : Agree a b) {x y : Strand P} {es : List Effect}
    (hs : x.unstep = y.unstep) :
    Alike (.next (a.setStrand x) es) (.next (b.setStrand y) es) :=
  (h.set hs).next es

private theorem goto_unstep {x y : Strand P} {p : P} (h : x.unstep = y.unstep) :
    (x.goto p).unstep = (y.goto p).unstep := by
  have hf := congrArg Strand.frames h
  change x.frames = y.frames at hf
  cases he : y.frames with
  | nil => simpa only [Strand.goto, hf, he] using h
  | cons f fs =>
    simp only [Strand.goto, hf, he]
    have heq := congrArg (fun t : Strand P => { t with frames := { f with point := p } :: fs }) h
    exact heq

private theorem changeSteps_reach (st : Strand P) (k : Nat) :
    ({ st with steps := k } : Strand P).reach = st.reach := rfl

private theorem changeSteps_writes (st : Strand P) (k : Nat) :
    ({ st with steps := k } : Strand P).writes = st.writes := rfl

private theorem changeSteps_reached (st : Strand P) (k : Nat) (p : Place) :
    ({ st with steps := k } : Strand P).reached p = st.reached p := rfl

set_option maxHeartbeats 2000000 in
private theorem Agree.control (h : Agree a b) (env : Env) (st : Strand P) (k : Nat) (f : Frame P)
    (fs : List (Frame P)) (ctl : Control P) (xs : List Access) (es : List Effect) :
    Alike (applyControl env a { st with steps := k } f fs ctl xs es)
      (applyControl env b st f fs ctl xs es) := by
  cases ctl with
  | goto => exact h.install rfl
  | call =>
    simp only [applyControl, h.store, h.counts]
    exact (((h.withStore _).emit _ _).setCounts _ _).install rfl
  | ret results =>
    cases fs with
    | nil =>
      simp only [applyControl, h.store, List.isEmpty_nil, Bool.and_true, ↓reduceIte, changeSteps_writes]
      repeat' split
      all_goals first
        | exact (((h.withStore b.store).finish _).emit _ _).next _
        | exact (h.lastReturn _ _).install rfl
        | exact h.install rfl
        | (rename_i hx _ _ hy; exact ((h.write _ _ _ _).ok_ok hx hy).install rfl)
        | (rename_i hx _ _ hy; exact ((h.write _ _ _ _).ok_error hx hy).elim)
        | (rename_i hx _ _ hy; exact ((h.write _ _ _ _).error_ok hx hy).elim)
        | (rename_i hx _ _ hy; obtain rfl := (h.write _ _ _ _).error_error hx hy; rfl)
        | rfl
    | cons g rest =>
      have he := h.emitActivationEnd st.id f.act
      have hd := he.dropActivations [f.act]
      simp only [applyControl, h.store, List.isEmpty_cons, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals first
        | (rename_i hx _ _ hy; exact ((hd.writePairs _ _ _).ok_ok hx hy).install rfl)
        | (rename_i hx _ _ hy; exact ((hd.writePairs _ _ _).ok_error hx hy).elim)
        | (rename_i hx _ _ hy; exact ((hd.writePairs _ _ _).error_ok hx hy).elim)
        | (rename_i hx _ _ hy; obtain rfl := (hd.writePairs _ _ _).error_error hx hy; rfl)
        | rfl
  | tail entry args rel =>
    simp only [applyControl, h.store, h.counts, changeSteps_writes, changeSteps_reached]
    repeat' split
    all_goals first
      | exact (((h.withStore _).emit _ _).setCounts _ _).install rfl
      | rfl
  | start =>
    simp only [applyControl, h.store, h.counts]
    exact ((((h.withStore _).push _).setCounts _ _).emit _ _).install rfl
  | join => exact h.install rfl
  | joinOne d =>
    simp only [applyControl]
    erw [h.child f.children d]
    split
    · rename_i heq
      erw [heq]
      exact h.install rfl
    · rename_i heq
      erw [heq] <;> rfl
  | overlap ms cs =>
    let c := b.counts f.origin
    have hc := h.setCounts f.origin { c with sites := c.sites + 1 }
    simp only [applyControl, h.counts, changeSteps_reach]
    split
    · obtain ⟨hp, hi⟩ := hc.start st.id f.origin c.sites cs st.reach 0 ms
      apply hp.install
      rw [hi]
      rfl
    · obtain ⟨hp, hi⟩ := hc.inOrder f.origin c.sites 0 ms
      rw [hi]
      exact (hp.emit _ _).install rfl
  | create kind w v d =>
    simp only [applyControl, h.counts, changeSteps_writes, changeSteps_reached]
    rcases (h.create st.id st.writes (f.origin, (b.counts f.origin).creations) kind w v (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · rfl
    · exact (he.setCounts _ _).install rfl
  | share o d =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    rcases (h.share st.id st.writes o (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · rfl
    · exact he.install rfl
  | close p d =>
    simp only [applyControl, h.store, changeSteps_writes, changeSteps_reached]
    rcases (h.close st.id st.writes (st.reached p) (st.reached d)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · rfl
    · exact he.install rfl
  | scopeExit =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    split
    · split
      · exact h.install rfl
      · exact (h.emit _ _).install rfl
    · rfl
  | atomicBegin o =>
    simp only [applyControl, changeSteps_reach]
    by_cases ht : (!st.reach.holding.isEmpty) = true
    · erw [ite_eq_left ht, ite_eq_left ht] <;> rfl
    · erw [ite_eq_right ht, ite_eq_right ht]
      rcases (h.beginAtomic st.id o).out with
        ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
      · rfl
      · exact he.install rfl
  | atomicEnd =>
    simp only [applyControl]
    rcases (h.complete st.id st.holding).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · rfl
    · exact he.install rfl
  | host fn args waits d ws next =>
    -- The left result is split before the right one, each write before
    -- what follows it, so the names of the four results are in that order;
    -- each split names the result, what it holds and the equation.
    have hc := h.setCounts f.origin
      { b.counts f.origin with hostCalls := (b.counts f.origin).hostCalls + 1 }
    simp only [applyControl, h.counts, changeSteps_writes, changeSteps_reached]
    repeat' split
    all_goals first
      | exact (hc.emit _ _).install rfl
      | (rename_i wx _ _ wy
         obtain rfl := ((hc.emit _ _).writePairs _ _ _).error_error wx wy
         rfl)
      | (rename_i wx _ _ wy _ _ _
         exact (((hc.emit _ _).writePairs _ _ _).error_ok wx wy).elim)
      | (rename_i wx _ _ _ _ _ wy
         exact (((hc.emit _ _).writePairs _ _ _).ok_error wx wy).elim)
      | (rename_i wx _ _ lx _ _ wy _ _ ly
         have hw := (((hc.emit _ _).writePairs _ _ _).ok_ok wx wy).write st.id st.writes (st.reached d)
           (env.inputs.hostOutcome f.origin (b.counts f.origin).hostCalls)
         first
           | exact (hw.ok_ok lx ly).install rfl
           | exact (hw.ok_error lx ly).elim
           | exact (hw.error_ok lx ly).elim
           | (obtain rfl := hw.error_error lx ly; rfl))
      | rfl
  | input d =>
    simp only [applyControl, h.counts, changeSteps_writes, changeSteps_reached]
    rcases (h.write st.id st.writes (st.reached d) (env.inputs.inputValue f.origin (b.counts f.origin).inputs)).out with
      ⟨_, hl, hr⟩ | ⟨_, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · rfl
    · exact (he.setCounts _ _).install rfl
  | endExecution fn args status =>
    simp only [applyControl, h.counts]
    split
    · rfl
    · exact (((h.finish _).emit _ _).setCounts _ _).next _

private theorem Agree.row [Code C P] (h : Agree a b) (c : C) (env : Env) (st : Strand P) (k : Nat) :
    Alike (rowStep c env a { st with steps := k }) (rowStep c env b st) := by
  simp only [rowStep, h.store, changeSteps_reach]
  split
  · rfl
  · split
    · rfl
    · exact (((h.withStore _).emit _ _).claims _).control env st k _ _ _ _ _

private theorem Agree.pending (h : Agree a b) (st : Strand P) (k : Nat) (p : Pending) :
    Alike (pendingStep a { st with steps := k } p) (pendingStep b st p) := by
  cases p with
  | release p w =>
    simp only [pendingStep, h.store]
    rcases (h.release w st.id p).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · rfl
    · exact he.install rfl
  | endOfLife o r =>
    simp only [pendingStep]
    rcases (h.life st.id o r).out with
      ⟨_, hl, hr⟩ | ⟨_, _, _, he, hl, hr⟩ <;> simp only [hl, hr]
    · rfl
    · exact he.install rfl
  | drop act =>
    have he := h.emitActivationEnd st.id act
    simp only [pendingStep, h.store]
    split
    · rfl
    · exact (he.dropActivations [act]).install rfl

private theorem Agree.busy (h : Agree a b) (s : StrandId) (o : ObjId) :
    (a.strands.any fun x => x.id != s && x.holding.contains o) =
      (b.strands.any fun x => x.id != s && x.holding.contains o) := by
  have he := h.view (fun m : Machine P => m.strands.any fun x => x.id != s && x.holding.contains o)
  simp only [Machine.forget, List.any_map] at he
  exact he

private theorem Agree.atomic (h : Agree a b) (st : Strand P) (k : Nat) (o : ObjId)
    (hd : Atomic) (seen : List (Held × Nat)) (p : P) :
    Alike (atomicStep a { st with steps := k } o hd seen p) (atomicStep b st o hd seen p) := by
  simp only [atomicStep, h.store, h.obj, h.busy]
  split
  · split
    · exact (h.emit _ _).install rfl
    · rfl
  · split
    · rfl
    · split
      · rfl
      · exact (h.emit _ _).install (goto_unstep rfl)
      · split
        · exact h.install rfl
        · rfl

/-! ## A strand and its turn -/

private theorem noExhaustion {env : Env} (hx : ∀ s n, env.exhaust s n = false) (m : Machine P) :
    m.exhausted env = false := by
  simp [Machine.exhausted, hx]

set_option maxHeartbeats 1000000 in
private theorem Agree.step [Code C P] (h : Agree a b) (c : C) (env : Env) (s : StrandId)
    (hx : ∀ s n, env.exhaust s n = false) :
    Alike (stepStrand c env a s) (stepStrand c env b s) := by
  have hend : a.ended = b.ended := h.view Machine.ended
  simp only [stepStrand, hend, noExhaustion hx, Bool.false_eq_true, ite_false]
  split
  · rfl
  · rcases (h.lookup s).out with ⟨ha, hb⟩ | ⟨st, k, ha, hb⟩
    · rw [ha, hb] <;> rfl
    · simp only [ha, hb, h.waiting, changeSteps_reach, changeSteps_writes, changeSteps_reached]
      split
      · rfl
      · split
        · rename_i p rest _
          exact h.pending { st with steps := st.steps + 1, pending := rest } (k + 1) p
        · split
          · exact h.row c env { st with steps := st.steps + 1 } (k + 1)
          · rename_i ids cs p _
            split
            · rfl
            · rcases ((h.emit s (ids.map EvKind.join)).reduceAll s st.reach
                  (ids.map fun i => (i, 0)) 0 cs).out with
                ⟨_, ht, hu⟩ | ⟨_, _, hr, ht, hu⟩
              · erw [ht, hu] <;> rfl
              · erw [ht, hu]
                rcases (hr.results s st.reach ids).out with
                  ⟨_, hm, hn⟩ | ⟨m, n, hj, hm, hn⟩ <;> simp only [hm, hn]
                · rfl
                · have he := hj.emitActivationEnds s (ids.map fun i => (i, 0))
                  exact (he.dropActivations _).install (goto_unstep rfl)
          · rename_i call dest _ p produced _
            cases produced with
            | none => rfl
            | some v =>
              rcases ((h.emit s [.hostResume call]).write s st.writes (st.reached dest) v).out with
                ⟨_, ht, hu⟩ | ⟨_, _, he, ht, hu⟩ <;> simp only [ht, hu]
              · rfl
              · exact he.install (goto_unstep rfl)
          · exact h.atomic { st with steps := st.steps + 1 } (k + 1) _ _ _ _

private theorem Agree.turn (h : Agree a b) (env : Env) (s : StrandId) (k : Nat) (e : Effect) :
    inTurn env a s k e = inTurn env b s k e := by
  have hs : a.shared = b.shared := h.view Machine.shared
  have hh : a.hostDone = b.hostDone := h.view Machine.hostDone
  have he : a.ends = b.ends := h.view Machine.ends
  cases e <;> simp only [inTurn, h.origin, h.obj, hs, hh, he]

private theorem Agree.inTurn (h : Agree a b) (env : Env) (s : StrandId) (es : List Effect) :
    stepInTurn env a s es = stepInTurn env b s es := by
  simp only [stepInTurn, h.turn]

end ForgetProof

open ForgetProof

theorem stepsIgnoreTraceAndCounts : StepsIgnoreTraceAndCounts := by
  intro C P inst c env m s hx
  have h : Agree m.forget m := m.forget_forget
  exact h.step c env s hx

/-- The inputs also allow the same step. The effect counters used to
commit it are separate from each strand's count of steps. -/
theorem stepBy_forget {C P : Type} [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (hx : ∀ x n, env.exhaust x n = false) :
    (stepBy c env m.forget s).map Machine.forget = (stepBy c env m s).map Machine.forget := by
  have h : Agree m.forget m := m.forget_forget
  let take := fun step : StrandStep P =>
    match step with
    | .next n es => if stepInTurn env m s es then some (commit n es) else none
    | _ => none
  have ht (step : StrandStep P) :
      (take step).map Machine.forget = take (step.map Machine.forget) := by
    cases step with
    | next n es =>
      simp only [take, StrandStep.map]
      split <;> rfl
    | _ => rfl
  unfold stepBy
  simp only [h.inTurn]
  exact (ht (stepStrand c env m.forget s)).trans
    ((congrArg take (stepsIgnoreTraceAndCounts C P c env m s hx)).trans
      (ht (stepStrand c env m s)).symm)

end Kernel
