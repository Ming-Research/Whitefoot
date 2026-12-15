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

private theorem Agree.store (h : Agree a b) : a.store = b.store :=
  congrArg Machine.store (show a.forget = b.forget from h)

private theorem Agree.obj (h : Agree a b) (o : ObjId) : a.obj? o = b.obj? o :=
  congrArg (fun m : Machine P => m.obj? o) (show a.forget = b.forget from h)

private theorem Agree.walk (h : Agree a b) (o : ObjId) : a.walk? o = b.walk? o :=
  congrArg (fun m : Machine P => m.walk? o) (show a.forget = b.forget from h)

private theorem Agree.counts (h : Agree a b) (s : StrandId) : a.counts s = b.counts s :=
  congrArg (fun m : Machine P => m.counts s) (show a.forget = b.forget from h)

private inductive Lookup : Option (Strand P) → Option (Strand P) → Prop
  | absent : Lookup none none
  | found (st : Strand P) (k : Nat) : Lookup (some { st with steps := k }) (some st)

private theorem Agree.lookup (h : Agree a b) (s : StrandId) :
    Lookup (a.strand? s) (b.strand? s) := by
  have he := congrArg (fun m : Machine P => m.strand? s) (show a.forget = b.forget from h)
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
  cases h.lookup s <;> rfl

private theorem Agree.withStore (h : Agree a b) (t : Store) :
    Agree { a with store := t } { b with store := t } :=
  congrArg (fun m : Machine P => { m with store := t }) (show a.forget = b.forget from h)

private theorem Agree.finish (h : Agree a b) (v : Held) :
    Agree { a with ended := some v } { b with ended := some v } :=
  congrArg (fun m : Machine P => { m with ended := some v }) (show a.forget = b.forget from h)

private theorem Agree.setObj (h : Agree a b) (o : ObjId) (v : Obj) :
    Agree (a.setObj o v) (b.setObj o v) :=
  congrArg (fun m : Machine P => m.setObj o v) (show a.forget = b.forget from h)

private theorem Agree.setCounts (h : Agree a b) (s : StrandId) (c : Counts) :
    Agree (a.setCounts s c) (b.setCounts s c) :=
  congrArg (fun m : Machine P => m.setCounts s c) (show a.forget = b.forget from h)

private theorem Agree.push (h : Agree a b) (st : Strand P) :
    Agree { a with strands := a.strands ++ [st] } { b with strands := b.strands ++ [st] } := by
  have he := congrArg (fun m : Machine P => { m with strands := m.strands ++ [st.unstep] })
    (show a.forget = b.forget from h)
  simpa only [Agree, Machine.forget, List.map_append, List.map_cons, List.map_nil] using he

private theorem Agree.key (h : Agree a b) (x : StrandId × MemberKey) :
    Agree { a with members := a.members ++ [x] } { b with members := b.members ++ [x] } :=
  congrArg (fun m : Machine P => { m with members := m.members ++ [x] }) (show a.forget = b.forget from h)

private theorem forget_set (m : Machine P) (st : Strand P) :
    (m.setStrand st).forget = m.forget.setStrand st.unstep := by
  have he : Strand.unstep ∘ (fun x : Strand P => if x.id == st.id then st else x) =
      (fun x : Strand P => if x.id == st.unstep.id then st.unstep else x) ∘ Strand.unstep := by
    funext x
    simp only [Function.comp_apply, Strand.unstep]
    split <;> rfl
  simp only [Machine.setStrand, Machine.forget, List.map_map, he]

private theorem Agree.set (h : Agree a b) {x y : Strand P} (hs : x.unstep = y.unstep) :
    Agree (a.setStrand x) (b.setStrand y) := by
  unfold Agree at *
  rw [forget_set, forget_set, h, hs]

private theorem Agree.append (h : Agree a b) (es : Array Event) :
    Agree { a with trace := a.trace ++ es } { b with trace := b.trace ++ es } := by
  have ht := congrArg (fun m : Machine P => m.trace.toList) (show a.forget = b.forget from h)
  simp only [Machine.forget, history, List.toList_toArray] at ht
  have he := congrArg (fun m : Machine P => { m with trace := (history (b.trace ++ es)).toArray })
    (show a.forget = b.forget from h)
  simpa only [Agree, Machine.forget, history, Array.toList_append, List.filter_append, ht] using he

private theorem Agree.emit (h : Agree a b) (s : StrandId) (ks : List EvKind) :
    Agree (a.emit s ks) (b.emit s ks) := by
  have hr : a.record = b.record := congrArg Machine.record (show a.forget = b.forget from h)
  simp only [Machine.emit, hr, h.origin]
  split
  · exact h.append _
  · exact h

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

private theorem Agree.write (h : Agree a b) (s : StrandId) (hs : List ObjId) (d : Place) (v : Held) :
    Write (lifecycleWrite a s hs d v) (lifecycleWrite b s hs d v) := by
  simp only [lifecycleWrite, h.store]
  split
  · exact .ok ((h.withStore _).emit _ _)
  · exact .error _

private theorem Agree.create (h : Agree a b) (s : StrandId) (hs : List ObjId) (o : ObjId)
    (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) (d : Place) :
    Write (Kernel.create a s hs o kind w v d) (Kernel.create b s hs o kind w v d) := by
  let add := fun m : Machine P =>
    { m with store := m.store.setRoot (kind.root o) (some (.owned v)),
             objects := m.objects ++ [(o, { kind, handles := 1 })], walks := m.walks ++ [(o, w)] }
  have ha : Agree (add a) (add b) := congrArg add (show a.forget = b.forget from h)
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
    cases h.endOne s o none with
    | error => exact .error _
    | ok he _ =>
      cases ih he with
      | error => exact .error _
      | ok hg _ => exact .ok hg _

private theorem Agree.complete (h : Agree a b) (s : StrandId) (os : List ObjId) :
    Work (completeStatement a s os) (completeStatement b s os) := by
  induction os generalizing a b with
  | nil => exact .ok h []
  | cons o os ih =>
    simp only [completeStatement]
    cases (h.emit s [.atomicEnd o]).endOne s o none with
    | error => exact .error _
    | ok he _ =>
      cases ih he with
      | error => exact .error _
      | ok hg _ => exact .ok hg _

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
    cases h.reduce s r acts i c with
    | error => exact .error _
    | ok he => apply ih; exact he

private theorem Agree.results (h : Agree a b) (s : StrandId) (r : StrandReach) (ids : List StrandId) :
    Write (joinResults a s r ids) (joinResults b s r ids) := by
  induction ids generalizing a b with
  | nil => exact .ok h
  | cons i ids ih =>
    simp only [joinResults]
    cases h.lookup i with
    | absent => exact ih h
    | found x k =>
      cases hd : x.resultTo with
      | none => simp only [hd]; exact ih h
      | some d =>
        cases hv : x.result with
        | none => simp only [hd, hv]; exact .error _
        | some v =>
          simp only [hd, hv]
          cases h.write s r.writeHolding (d.redirectBy r.redirect) v with
          | error => exact .error _
          | ok he => exact ih he

private theorem Agree.waiting (h : Agree a b) (ids : List StrandId) :
    waitingAtJoin a ids = waitingAtJoin b ids := by
  unfold waitingAtJoin
  congr 1
  funext i
  cases h.lookup i <;> rfl

private theorem Agree.child (h : Agree a b) (ids : List StrandId) (d : Place) :
    (ids.find? fun i => match a.strand? i with
      | some x => x.resultTo == some d
      | none => false) =
    (ids.find? fun i => match b.strand? i with
      | some x => x.resultTo == some d
      | none => false) := by
  congr 1
  funext i
  cases h.lookup i <;> rfl

/-! ## The control of a row

The stepping strand may have any count on the left. In particular this
allows the increment from zero as well as the increment from the original
count in `stepStrand`. -/

private def Alike (x y : StrandStep P) : Prop :=
  x.map Machine.forget = y.map Machine.forget

private theorem Agree.next (h : Agree a b) (es : List Effect) :
    Alike (.next a es) (.next b es) :=
  congrArg (fun m => StrandStep.next m es) (show a.forget = b.forget from h)

private theorem Agree.install (h : Agree a b) {x y : Strand P} {es : List Effect}
    (hs : x.unstep = y.unstep) :
    Alike (.next (a.setStrand x) es) (.next (b.setStrand y) es) :=
  (h.set hs).next es

private theorem goto_unstep {x y : Strand P} {p : P} (h : x.unstep = y.unstep) :
    (x.goto p).unstep = (y.goto p).unstep := by
  have hf : x.frames = y.frames := congrArg Strand.frames h
  cases he : y.frames with
  | nil => simpa only [Strand.goto, hf, he] using h
  | cons f fs =>
    simp only [Strand.goto, hf, he]
    exact congrArg (fun t : Strand P => { t with frames := { f with point := p } :: fs }) h

private theorem changeSteps_reach (st : Strand P) (k : Nat) :
    ({ st with steps := k } : Strand P).reach = st.reach := rfl

private theorem changeSteps_origin (st : Strand P) (k : Nat) :
    ({ st with steps := k } : Strand P).origin = st.origin := rfl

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
  | ret v =>
    have he := h.emit st.id (activationEnd b.store f.act)
    have hd := he.withStore ((b.emit st.id (activationEnd b.store f.act)).store.dropActivation f.act)
    simp only [applyControl, h.store, he.store, changeSteps_writes, changeSteps_reached]
    split
    · rfl
    · split
      · exact ((h.finish _).emit _ _).next _
      · split
        · rfl
        · split
          · rfl
          · cases fs with
            | nil => exact h.install rfl
            | cons g rest =>
              cases hv : f.dest with
              | none => simp only [hv]; exact hd.install rfl
              | some d =>
                cases v with
                | none => simp only [hv]; exact hd.install rfl
                | some v =>
                  simp only [hv]
                  cases hd.write st.id st.writes (st.reached d) (.owned v) with
                  | error => rfl
                  | ok hw => exact hw.install rfl
  | start =>
    simp only [applyControl, h.store, h.counts]
    exact ((((h.withStore _).push _).setCounts _ _).emit _ _).install rfl
  | join => exact h.install rfl
  | joinOne d =>
    simp only [applyControl, h.child f.children d]
    split
    · exact h.install rfl
    · rfl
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
    cases h.create st.id st.writes (f.origin, (b.counts f.origin).creations) kind w v (st.reached d) with
    | error => rfl
    | ok he => exact (he.setCounts _ _).install rfl
  | share o d =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    cases h.share st.id st.writes o (st.reached d) with
    | error => rfl
    | ok he => exact he.install rfl
  | close p d =>
    simp only [applyControl, h.store, changeSteps_writes, changeSteps_reached]
    cases h.close st.id st.writes (st.reached p) (st.reached d) with
    | error => rfl
    | ok he _ => exact he.install rfl
  | scopeExit =>
    simp only [applyControl, changeSteps_writes, changeSteps_reached]
    split
    · split
      · exact h.install rfl
      · exact (h.emit _ _).install rfl
    · rfl
  | atomicBegin o =>
    simp only [applyControl, changeSteps_reach]
    split
    · rfl
    · cases h.beginAtomic st.id o with
      | error => rfl
      | ok he => exact he.install rfl
  | atomicEnd =>
    simp only [applyControl]
    cases h.complete st.id st.holding with
    | error => rfl
    | ok he _ => exact he.install rfl
  | host =>
    simp only [applyControl, h.counts]
    split
    · rfl
    · exact ((h.emit _ _).setCounts _ _).install rfl
  | hostNow d =>
    simp only [applyControl, h.counts, changeSteps_writes, changeSteps_reached]
    cases (h.emit st.id [.hostNow xs]).write st.id st.writes (st.reached d)
      (env.inputs.hostOutcome f.origin (b.counts f.origin).hostCalls) with
    | error => rfl
    | ok he => exact (he.setCounts _ _).install rfl
  | input d =>
    simp only [applyControl, h.counts, changeSteps_writes, changeSteps_reached]
    cases h.write st.id st.writes (st.reached d) (env.inputs.inputValue f.origin (b.counts f.origin).inputs) with
    | error => rfl
    | ok he => exact (he.setCounts _ _).install rfl
  | endExecution => exact ((h.finish _).emit _ _).next _

private theorem Agree.row [Code C P] (h : Agree a b) (c : C) (env : Env) (st : Strand P) (k : Nat) :
    Alike (rowStep c env a { st with steps := k }) (rowStep c env b st) := by
  cases hf : st.frames with
  | nil => simp only [rowStep, hf]; rfl
  | cons f fs =>
    cases hr : execRow st.reach (Code.rowAt c f.point f.act) b.store [] with
    | stuck => simp only [rowStep, h.store, changeSteps_reach, hf, hr]; rfl
    | ok t evs ctl =>
      simp only [rowStep, h.store, changeSteps_reach, hf, hr]
      exact (((h.withStore t).emit st.id (evs.map RowEvent.toEvKind)).claims
        (RowEvent.accesses evs)).control env st k f fs ctl _ _

private theorem Agree.pending (h : Agree a b) (st : Strand P) (k : Nat) (p : Pending) :
    Alike (pendingStep a { st with steps := k } p) (pendingStep b st p) := by
  cases p with
  | release p w =>
    simp only [pendingStep, h.store]
    cases h.release w st.id p with
    | error => rfl
    | ok he _ => exact he.install rfl
  | endOfLife o r =>
    simp only [pendingStep]
    cases h.life st.id o r with
    | error => rfl
    | ok he _ => exact he.install rfl

private theorem Agree.busy (h : Agree a b) (s : StrandId) (o : ObjId) :
    (a.strands.any fun x => x.id != s && x.holding.contains o) =
      (b.strands.any fun x => x.id != s && x.holding.contains o) := by
  have he := congrArg (fun m : Machine P => m.strands.any fun x => x.id != s && x.holding.contains o)
    (show a.forget = b.forget from h)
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
  have hend : a.ended = b.ended := congrArg Machine.ended (show a.forget = b.forget from h)
  simp only [stepStrand, hend, noExhaustion hx, Bool.false_eq_true, ite_false]
  split
  · rfl
  · cases h.lookup s with
    | absent => rfl
    | found st k =>
      cases hc : st.completed with
      | true => simp only [hc, ite_true]; rfl
      | false =>
        cases hp : st.pending with
        | cons p ps =>
          simp only [hc, Bool.false_eq_true, ite_false, hp]
          exact h.pending { st with steps := st.steps + 1, pending := ps } (k + 1) p
        | nil =>
          cases hm : st.mode with
          | run =>
            simp only [hc, Bool.false_eq_true, ite_false, hp, hm]
            exact h.row c env { st with steps := st.steps + 1 } (k + 1)
          | atomic o hd seen p =>
            simp only [hc, Bool.false_eq_true, ite_false, hp, hm]
            exact h.atomic { st with steps := st.steps + 1 } (k + 1) o hd seen p
          | host dest p =>
            simp only [hc, Bool.false_eq_true, ite_false, hp, hm, h.counts, changeSteps_origin,
              changeSteps_writes, changeSteps_reached]
            cases (h.emit s [.hostOutcome]).write s st.writes (st.reached dest)
                (env.inputs.hostOutcome st.origin ((b.counts st.origin).hostCalls - 1)) with
            | error => rfl
            | ok he => exact he.install (goto_unstep rfl)
          | joining ids cs p =>
            simp only [hc, Bool.false_eq_true, ite_false, hp, hm, h.waiting, changeSteps_reach]
            split
            · rfl
            · let acts : List ActId := ids.map fun i => (i, 0)
              cases (h.emit s (ids.map EvKind.join)).reduceAll s st.reach acts 0 cs with
              | error => rfl
              | ok hr =>
                cases hr.results s st.reach ids with
                | error => rfl
                | @ok m n hj =>
                  have he := hj.emit s (acts.flatMap (activationEnd n.store))
                  simp only [hj.store, he.store]
                  exact (he.withStore _).install (goto_unstep rfl)

private theorem Agree.turn (h : Agree a b) (env : Env) (s : StrandId) (k : Nat) (e : Effect) :
    inTurn env a s k e = inTurn env b s k e := by
  have hs : a.shared = b.shared := congrArg Machine.shared (show a.forget = b.forget from h)
  have hh : a.hostDone = b.hostDone := congrArg Machine.hostDone (show a.forget = b.forget from h)
  have he : a.ends = b.ends := congrArg Machine.ends (show a.forget = b.forget from h)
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
