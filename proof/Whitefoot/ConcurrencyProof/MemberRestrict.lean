import Whitefoot.ConcurrencyLemmas

/-! # Restricting the member premises to an earlier machine

The trace grows, but cleanup classification also consults the object
table. A recorded end of life witnesses a dead object with zero handles
at every later lookup. Thus an access cannot become cleanup after the
prefix in which it occurred.
-/

namespace Kernel
namespace MemberRestriction

variable {P : Type} {a m n u : Machine P} {s : StrandId} {o : ObjId} {ob : Obj}

private def ZeroHandles (m : Machine P) (o : ObjId) : Prop :=
  ∃ ob, m.obj? o = some ob ∧ ob.handles = 0

private def Queued (m : Machine P) (ps : List Pending) : Prop :=
  ∀ o r, Pending.endOfLife o r ∈ ps → ZeroHandles m o

private def Ended (m : Machine P) (o : ObjId) : Prop :=
  ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 ∧ ob.live = false

/-- Zero is permanent. After death the kind also stays fixed. Other
fields, such as the count of claims, are immaterial. -/
private def Keeps (m n : Machine P) : Prop :=
  ∀ o ob, m.obj? o = some ob → ob.handles = 0 →
    ∃ v, n.obj? o = some v ∧ v.handles = 0 ∧
      (ob.live = false → v.live = false ∧ v.kind = ob.kind)

private structure Progress (m n : Machine P) : Prop where
  trace : m.trace.toList <+: n.trace.toList
  members : m.members ⊆ n.members
  keeps : Keeps m n
  queued : ∀ st ∈ n.strands, Queued n st.pending
  ended : ∀ e ∈ n.trace.toList, ∀ o r, e.kind = .endOfLife o r → Ended n o

private theorem Keeps.refl (m : Machine P) : Keeps m m :=
  fun _ ob ho hz => ⟨ob, ho, hz, fun hd => ⟨hd, rfl⟩⟩

private theorem Keeps.trans (h : Keeps a m) (g : Keeps m n) : Keeps a n := by
  intro o ob ho hz
  obtain ⟨v, hv, zv, dv⟩ := h o ob ho hz
  obtain ⟨w, hw, zw, dw⟩ := g o v hv zv
  exact ⟨w, hw, zw, fun d => ⟨(dw (dv d).1).1, (dw (dv d).1).2.trans (dv d).2⟩⟩

private theorem Keeps.queued (h : Keeps m n) {ps : List Pending} (q : Queued m ps) :
    Queued n ps := by
  intro o r hp
  obtain ⟨ob, ho, hz⟩ := q o r hp
  obtain ⟨v, hv, zv, _⟩ := h o ob ho hz
  exact ⟨v, hv, zv⟩

private theorem Queued.append {ps qs : List Pending} (hp : Queued m ps) (hq : Queued m qs) :
    Queued m (ps ++ qs) := by
  intro o r h
  exact (List.mem_append.mp h).elim (hp o r) (hq o r)

private theorem Progress.current (h : Progress a m) : Progress m m :=
  ⟨⟨[], by simp⟩, fun _ hx => hx, .refl _, h.queued, h.ended⟩

private theorem Progress.trans (h : Progress a m) (g : Progress m n) : Progress a n :=
  ⟨h.trace.trans g.trace, fun _ hx => g.members (h.members hx), h.keeps.trans g.keeps,
    g.queued, g.ended⟩

private theorem Progress.store (h : Progress a m) (t : Store) : Progress a { m with store := t } :=
  ⟨h.trace, h.members, h.keeps, h.queued, h.ended⟩

private theorem Progress.counts (h : Progress a m) (y : StrandId) (c : Counts) :
    Progress a (m.setCounts y c) :=
  ⟨h.trace, h.members, h.keeps, h.queued, h.ended⟩

private theorem Progress.finish (h : Progress a m) (v : Held) :
    Progress a { m with ended := some v } :=
  ⟨h.trace, h.members, h.keeps, h.queued, h.ended⟩

private theorem Progress.install (h : Progress a m) {st : Strand P} (q : Queued m st.pending) :
    Progress a (m.setStrand st) := by
  refine ⟨h.trace, h.members, h.keeps, ?_, h.ended⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split
  · exact q
  · exact h.queued y hy

private theorem Progress.empty (h : Progress a m) {st : Strand P} (hp : st.pending = []) :
    Progress a (m.setStrand st) := by
  apply h.install
  simp [hp, Queued]

private theorem Progress.more (h : Progress a m) {st : Strand P} (hp : st.pending = []) :
    Progress a { m with strands := m.strands ++ [st] } := by
  refine ⟨h.trace, h.members, h.keeps, ?_, h.ended⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.queued x hx
  · obtain rfl := List.mem_singleton.mp hx
    simp [hp, Queued]

private theorem Progress.member (h : Progress a m) (p : StrandId × MemberKey) :
    Progress a { m with members := m.members ++ [p] } :=
  ⟨h.trace, fun _ hx => List.mem_append_left _ (h.members hx), h.keeps, h.queued, h.ended⟩

/-! ## Emitted events -/

private def Quiet : EvKind → Prop
  | .endOfLife _ _ => False
  | _ => True

private theorem Progress.emitOf (h : Progress a m) (s : StrandId) (ks : List EvKind)
    (life : ∀ k ∈ ks, ∀ o r, k = .endOfLife o r → Ended m o) :
    Progress a (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨h.trace.trans ?_, h.members, h.keeps, h.queued, ?_⟩
    · simp only [Array.toList_append]
      exact ⟨_, rfl⟩
    · intro e he o r eq
      simp only [Array.toList_append, List.mem_append] at he
      rcases he with old | new
      · exact h.ended e old o r eq
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp new
        exact life k hk o r eq
  · exact h

private theorem Progress.emit (h : Progress a m) (s : StrandId) (ks : List EvKind)
    (quiet : ∀ k ∈ ks, Quiet k) : Progress a (m.emit s ks) := by
  apply h.emitOf
  rintro k hk o r rfl
  exact False.elim (quiet _ hk)

private theorem quietRows (es : List RowEvent) : ∀ k ∈ es.map RowEvent.toEvKind, Quiet k := by
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> trivial

private theorem quietArgs (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ bindEvents act args, Quiet k := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  cases v <;> simp [Held.targets] at he <;> subst k <;> trivial

private theorem quietExit (t : Store) (act : ActId) :
    ∀ k ∈ activationEnd t act, Quiet k := by
  unfold activationEnd
  split <;> simp [Quiet]

/-! ## Object lookups -/

private theorem lookupSet {q : ObjId} (ho : m.obj? o = some ob) (v : Obj) :
    (m.setObj q v).obj? o = some (if o = q then v else ob) := by
  let update := fun (p : ObjId × Obj) => if p.1 == q then (p.1, v) else p
  have key : ((fun p : ObjId × Obj => p.1 == o) ∘ update) = (fun p => p.1 == o) := by
    funext p
    simp only [Function.comp_apply, update]
    split <;> rfl
  change ((m.objects.map update).find? (·.1 == o)).map (·.2) = _
  rw [List.find?_map, key]
  unfold Machine.obj? at ho
  cases hf : m.objects.find? (·.1 == o) with
  | none => simp [hf] at ho
  | some p =>
    obtain ⟨i, x⟩ := p
    have hi : i = o := by simpa using List.find?_some hf
    subst i
    simp [hf] at ho
    subst x
    by_cases h : o = q <;> simp [update, h]

private theorem Progress.objects (h : Progress a m) (k : Keeps m n)
    (trace : n.trace = m.trace) (strands : n.strands = m.strands)
    (members : n.members = m.members) : Progress a n := by
  refine ⟨by rw [trace]; exact h.trace, by rw [members]; exact h.members, h.keeps.trans k, ?_, ?_⟩
  · intro st hs
    rw [strands] at hs
    exact k.queued (h.queued st hs)
  · intro e he o r eq
    rw [trace] at he
    obtain ⟨ob, ho, hz, hd⟩ := h.ended e he o r eq
    obtain ⟨v, hv, zv, dv⟩ := k o ob ho hz
    exact ⟨v, hv, zv, (dv hd).1⟩

private theorem Progress.update (h : Progress a m) (ho : m.obj? o = some ob) (v : Obj)
    (keep : ob.handles = 0 → v.handles = 0 ∧
      (ob.live = false → v.live = false ∧ v.kind = ob.kind)) :
    Progress a (m.setObj o v) := by
  refine h.objects ?_ rfl rfl rfl
  intro q x hx hz
  refine ⟨_, lookupSet hx v, ?_⟩
  by_cases same : q = o
  · subst q
    have eq := Option.some.inj (hx.symm.trans ho)
    subst x
    simpa using keep hz
  · simp [same, hz]

private theorem Progress.positive (h : Progress a m) (ho : m.obj? o = some ob)
    (pos : ob.handles ≠ 0) (v : Obj) : Progress a (m.setObj o v) :=
  h.update ho v (fun z => (pos z).elim)

private theorem Progress.claims (h : Progress a m) (as : List Access) :
    Progress a (m.noteClaims as) := by
  induction as generalizing m with
  | nil => exact h
  | cons x xs ih =>
    unfold Machine.noteClaims
    rw [List.foldl_cons]
    apply ih
    repeat' split
    all_goals first
      | exact h
      | (rename_i _ ho; exact h.update ho _ (fun z => ⟨z, fun d => ⟨d, rfl⟩⟩))

private theorem Progress.write (h : Progress a m) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m s hs p v = .ok n) : Progress a n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    apply (h.store _).emit
    exact quietRows _
  · cases ok

private theorem Progress.writes (h : Progress a m) {hs : List ObjId} {ps : List (Place × Held)}
    (ok : writePairs m s hs ps = .ok n) : Progress a n := by
  induction ps generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact h
  | cons pair ps ih =>
    obtain ⟨p, v⟩ := pair
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact ih (h.write hw) ok
    · cases ok

private theorem Progress.create (h : Progress a m) {hs : List ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : Kernel.create m s hs o k w v p = .ok n) : Progress a n := by
  let t := m.store.setRoot (k.root o) (some (.owned v))
  let b : Machine P :=
    { m with store := t, objects := m.objects ++ [(o, { kind := k, handles := 1 })],
             walks := m.walks ++ [(o, w)] }
  have hb : Progress a b := by
    refine h.objects ?_ rfl rfl rfl
    intro q x hx hz
    refine ⟨x, ?_, hz, fun d => ⟨d, rfl⟩⟩
    unfold Machine.obj? at hx ⊢
    cases hf : m.objects.find? (·.1 == q) with
    | none => simp [hf] at hx
    | some pair => simpa [b, List.find?_append, hf] using hx
  exact (hb.emit s [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }]
    (by simp [Quiet])).write ok

private theorem Progress.share (h : Progress a m) {hs : List ObjId} {p : Place}
    (ok : Kernel.share m s hs o p = .ok n) : Progress a n := by
  unfold Kernel.share at ok
  split at ok
  · rename_i x ho
    split at ok
    · rename_i pos
      exact ((h.positive ho (by simpa using pos) { x with handles := x.handles + 1 }).emit
        s [.share o] (by simp [Quiet])).write ok
    · cases ok
  · cases ok

private theorem Progress.beginAtomic (h : Progress a m)
    (ok : beginStatement m s o = .ok n) : Progress a n := by
  unfold beginStatement at ok
  split at ok
  · rename_i x ho
    split at ok
    · rename_i pos
      cases ok
      exact (h.positive ho (by simpa using pos) _).emit _ _ (by simp [Quiet])
    · cases ok
  · cases ok

/-! ## The last handle and the subsequent end of life -/

variable {ps : List Pending} {r : Option Place} {os : List ObjId}

private theorem zeroAfterEmit (hz : ZeroHandles m o) (s : StrandId) (ks : List EvKind) :
    ZeroHandles (m.emit s ks) o := by
  unfold Machine.emit
  split <;> exact hz

private theorem Progress.endOne (h : Progress a m) (ok : endHandle m s o r = .ok (n, ps)) :
    Progress a n ∧ Queued n ps := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · rename_i x ho
    split at ok
    · cases ok
    · rename_i pos
      let v := { x with handles := x.handles - 1, ended := x.ended + 1 }
      have next := (h.positive ho (by simpa using pos) v).emit s [.handleEnd o] (by simp [Quiet])
      split at ok
      · rename_i z
        cases ok
        refine ⟨next, ?_⟩
        intro q recv hp
        have eq := List.mem_singleton.mp hp
        cases eq
        apply zeroAfterEmit
        exact ⟨v, by simpa using lookupSet (q := o) ho v, by simpa [v] using z⟩
      · cases ok
        exact ⟨next, by simp [Queued]⟩

private theorem Progress.endMany (h : Progress a m) (ok : endHandles m s os = .ok (n, ps)) :
    Progress a n ∧ Queued n ps := by
  induction os generalizing a m n ps with
  | nil =>
    cases ok
    exact ⟨h, by simp [Queued]⟩
  | cons o os ih =>
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        obtain ⟨h₁, q₁⟩ := h.endOne first
        obtain ⟨h₂, q₂⟩ := ih h₁.current rest
        exact ⟨h₁.trans h₂, (h₂.keeps.queued q₁).append q₂⟩

private theorem Progress.complete (h : Progress a m)
    (ok : completeStatement m s os = .ok (n, ps)) : Progress a n ∧ Queued n ps := by
  induction os generalizing a m n ps with
  | nil =>
    cases ok
    exact ⟨h, by simp [Queued]⟩
  | cons o os ih =>
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        obtain ⟨h₁, q₁⟩ := (h.emit s [.atomicEnd o] (by simp [Quiet])).endOne first
        obtain ⟨h₂, q₂⟩ := ih h₁.current rest
        exact ⟨h₁.trans h₂, (h₂.keeps.queued q₁).append q₂⟩

private theorem Progress.close (h : Progress a m) {hs : List ObjId} {p d : Place}
    (ok : Kernel.close m s hs p d = .ok (n, ps)) : Progress a n ∧ Queued n ps := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i x t _ _ _ _
    exact ((h.store t).emit s [.access { kind := .consume, place := p }, .close x]
      (by simp [Quiet])).endOne ok
  · cases ok
  · cases ok

private theorem Progress.release (h : Progress a m) {w : Owned → List ObjId} {p : Place}
    (ok : Kernel.release w m s p = .ok (n, ps)) : Progress a n ∧ Queued n ps := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t _ _
    have base := (h.store t).emit s [.access { kind := .consume, place := p }] (by simp [Quiet])
    cases x with
    | owned v =>
      simp only at ok
      split at ok
      · exact base.endMany ok
      · exact (base.emit s [.free v.allocations] (by simp [Quiet])).endMany ok
    | _ => cases ok; exact ⟨base, by simp [Queued]⟩
  · cases ok

private theorem Progress.life (h : Progress a m) (hz : ZeroHandles m o)
    (ok : endOfLife m s o r = .ok (n, ps)) : Progress a n ∧ Queued n ps := by
  obtain ⟨x, ho, z⟩ := hz
  let v := { x with live := false }
  have dead : Ended (m.setObj o v) o :=
    ⟨v, by simpa using lookupSet (q := o) ho v, z, rfl⟩
  have next := h.update ho v (fun _ => ⟨z, fun _ => ⟨rfl, rfl⟩⟩)
  have event := next.emitOf s [.endOfLife o r.isSome] (by
    intro k hk q b eq
    obtain rfl := List.mem_singleton.mp hk
    cases eq
    exact dead)
  simp only [endOfLife, ho] at ok
  split at ok
  · cases ok
  · split at ok
    · split at ok
      · cases ok
        exact ⟨event, by simp [Queued]⟩
      · cases ok
    · repeat' split at ok
      all_goals first
        | (cases ok; done)
        | (cases ok
           refine ⟨?_, by simp [Queued]⟩
           apply (event.store _).emit
           simp [Quiet])

private theorem Progress.pending (h : Progress m m) {st : Strand P} {p : Pending} {es : List Effect}
    (owed : Queued m (p :: st.pending)) (ok : pendingStep m st p = .next n es) :
    Progress m n := by
  have tail : Queued m st.pending := fun o r hp => owed o r (List.mem_cons_of_mem _ hp)
  cases p with
  | release q w =>
    cases hr : Kernel.release w m st.id q with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      obtain ⟨g, fresh⟩ := h.release hr
      exact g.install (fresh.append (g.keeps.queued tail))
  | endOfLife o recv =>
    cases hr : endOfLife m st.id o recv with
    | error _ => simp [pendingStep, hr] at ok
    | ok res =>
      obtain ⟨b, more⟩ := res
      simp only [pendingStep, hr] at ok
      cases ok
      obtain ⟨g, fresh⟩ := h.life (owed o recv (by simp)) hr
      exact g.install (fresh.append (g.keeps.queued tail))
  | drop act =>
    simp only [pendingStep] at ok
    split at ok
    · cases ok
    · cases ok
      let b := m.emit st.id (activationEnd m.store act)
      have g := (h.emit st.id (activationEnd m.store act) (quietExit _ _)).store
        (b.store.dropActivation act)
      exact g.install (g.keeps.queued tail)

/-! ## Launches and joins -/

private theorem Progress.launch (h : Progress a m) (s y : StrandId) (site : Nat)
    (cells : List Cell) (reach : StrandReach) (i : Nat) (entries : List (P × List (String × Held))) :
    Progress a (startMembers m s y site cells reach i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [startMembers]
    apply ih
    apply Progress.emit
    · apply Progress.counts
      refine ((h.store _).more ?_).member _
      rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hb
      · trivial
      · exact quietArgs _ args _ hb

private theorem Progress.inOrder (h : Progress a m) (y : StrandId) (site i : Nat)
    (entries : List (P × List (String × Held))) :
    Progress a (inOrderMembers m y site i entries).1 := by
  induction entries generalizing m i with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨pt, args⟩ := e
    rw [inOrderMembers]
    apply ih
    apply Progress.counts
    exact (h.store _).member _

private theorem Progress.reduce (h : Progress a m) {reach : StrandReach} {acts : List ActId}
    {i : Nat} {cl : Cell} (ok : reduceCell m s reach acts i cl = .ok n) : Progress a n := by
  let reads := acts.map fun act => EvKind.access { kind := .read, place := copyPlace act i }
  have quiet : ∀ k ∈ reads, Quiet k := by
    intro k hk
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
    trivial
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · have g := h.emit s (.access { kind := .read, place := cl.cell.redirectBy reach.redirect }
          :: reads) (by
            intro k hk
            rcases List.mem_cons.mp hk with rfl | hm
            · trivial
            · exact quiet _ hm)
        exact g.write ok
    · cases ok
  · split at ok
    · exact (h.emit s reads quiet).write ok
    · cases ok
      exact h.emit s reads quiet

private theorem Progress.reduceAll (h : Progress a m) {reach : StrandReach} {acts : List ActId}
    {i : Nat} {cells : List Cell} (ok : reduceCells m s reach acts i cells = .ok n) :
    Progress a n := by
  induction cells generalizing m i with
  | nil => cases ok; exact h
  | cons cl cs ih =>
    rw [reduceCells] at ok
    split at ok
    · rename_i _ first
      exact ih (h.reduce first) ok
    · cases ok

private theorem Progress.results (h : Progress a m) {reach : StrandReach} {ids : List StrandId}
    (ok : joinResults m s reach ids = .ok n) : Progress a n := by
  induction ids generalizing m with
  | nil => cases ok; exact h
  | cons id ids ih =>
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact ih h ok
      | (rename_i _ hw; exact ih (h.write hw) ok)

private theorem Progress.exitAll (h : Progress a m) (s : StrandId) (acts : List ActId) :
    Progress a (m.emit s (acts.flatMap (activationEnd m.store))) := by
  apply h.emit
  intro k hk
  obtain ⟨act, _, mem⟩ := List.mem_flatMap.mp hk
  exact quietExit _ act k mem

private theorem gotoPending (st : Strand P) (pt : P) :
    (st.goto pt).pending = st.pending := by
  unfold Strand.goto
  split <;> rfl

/-! ## A committed step -/

variable {C : Type} [Code C P] {c : C} {env : Env} {st : Strand P} {es : List Effect}

private theorem Progress.control (h : Progress a m) (hp : st.pending = [])
    {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff : List Effect} (ok : applyControl env m st f callers ctl accs eff = .next n es) :
    Progress a n := by
  cases ctl <;> simp only [applyControl] at ok
  case goto =>
    cases ok
    exact h.empty hp
  case call entry args dest resume =>
    cases ok
    apply Progress.empty
    · apply Progress.counts
      exact (h.store _).emit _ _ (quietArgs _ args)
    · exact hp
  case ret result =>
    let b := m.emit st.id (activationEnd m.store f.act)
    have exit := (h.emit st.id (activationEnd m.store f.act) (quietExit _ _)).store
      (b.store.dropActivation f.act)
    cases callers <;> dsimp only at ok <;> repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok; exact h.empty hp)
      | (cases ok; exact (h.finish _).emit _ _ (by simp [Quiet]))
      | (rename_i _ hw; have out := exit.writes hw; cases ok; exact out.empty hp)
  case tail entry args rel =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        apply Progress.install
        · apply Progress.counts
          exact (h.store _).emit _ _ (quietArgs _ args)
        · simp [Queued, hp]
  case start entry args dest next =>
    cases ok
    apply Progress.empty
    · apply Progress.emit
      · apply Progress.counts
        apply (h.store _).more
        rfl
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hb
        · trivial
        · exact quietArgs _ args _ hb
    · exact hp
  case join =>
    cases ok
    exact h.empty hp
  case joinOne =>
    split at ok
    · cases ok
      exact h.empty hp
    · cases ok
  case overlap entries cells next =>
    let y := f.origin
    let ctr := m.counts y
    have g := h.counts y { ctr with sites := ctr.sites + 1 }
    split at ok
    · cases ok
      exact (g.launch st.id y ctr.sites cells st.reach 0 entries).empty hp
    · cases ok
      apply Progress.empty
      · apply (g.inOrder y ctr.sites 0 entries).emit
        intro k hk
        obtain ⟨⟨frame, _, args⟩, _, hb⟩ := List.mem_flatMap.mp hk
        exact quietArgs frame.act args _ hb
      · exact hp
  case create =>
    split at ok
    · rename_i _ hc
      cases ok
      exact ((h.create hc).counts _ _).empty hp
    · cases ok
  case share =>
    split at ok
    · rename_i _ hs
      cases ok
      exact (h.share hs).empty hp
    · cases ok
  case close =>
    split at ok
    · rename_i _ _ hc
      obtain ⟨g, q⟩ := h.close hc
      cases ok
      apply g.install
      simpa [hp] using q
    · cases ok
  case scopeExit ends rel next =>
    split at ok
    · have g : Progress a (if ends.isEmpty then m else m.emit st.id [.scopeEnd ends]) := by
        split
        · exact h
        · exact h.emit _ _ (by simp [Quiet])
      cases ok
      apply g.install
      simp [Queued, hp]
    · cases ok
  case atomicBegin =>
    split at ok
    · cases ok
    · split at ok
      · rename_i _ hb
        cases ok
        exact (h.beginAtomic hb).empty hp
      · cases ok
  case atomicEnd =>
    split at ok
    · rename_i _ _ hc
      obtain ⟨g, q⟩ := h.complete hc
      cases ok
      apply g.install
      simpa [hp] using q
    · cases ok
  case host fn args waits dest writes next =>
    let k := m.counts f.origin
    have counted := h.counts f.origin { k with hostCalls := k.hostCalls + 1 }
    split at ok
    · split at ok
      · cases ok
      · cases ok
        exact (counted.emit _ _ (by simp [Quiet])).empty hp
    · split at ok
      · cases ok
      · rename_i b hw
        let ws := (writes.map st.reached).zip (env.inputs.hostWrites f.origin k.hostCalls)
        have g := (counted.emit st.id [.hostNow fn args k.hostCalls
          (env.inputs.hostOutcome f.origin k.hostCalls) (ws.map Prod.snd) accs]
          (by simp [Quiet])).writes hw
        split at ok
        · rename_i _ hd
          cases ok
          exact (g.write hd).empty hp
        · cases ok
  case input =>
    split at ok
    · rename_i _ hw
      cases ok
      exact ((h.write hw).counts _ _).empty hp
    · cases ok
  case endExecution =>
    split at ok <;> try contradiction
    cases ok
    exact ((h.finish _).emit _ _ (by simp [Quiet])).counts _ _

private theorem Progress.row (h : Progress a m) (hp : st.pending = [])
    (ok : rowStep c env m st = .next n es) : Progress a n := by
  unfold rowStep at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · rename_i store evs ctl _
      have g := (h.store store).emit st.id _ (quietRows evs)
      exact (g.claims (RowEvent.accesses evs)).control hp ok

private theorem Progress.atomic (h : Progress a m) (hp : st.pending = []) {header : Atomic}
    {seen : List (Held × Nat)} {pt : P}
    (ok : atomicStep m st o header seen pt = .next n es) : Progress a n := by
  simp only [atomicStep] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (cases ok; exact h.empty hp)
    | (cases ok; exact (h.emit _ _ (by simp [Quiet])).empty hp)
    | (cases ok
       apply Progress.empty _ (by rw [gotoPending]; exact hp)
       apply h.emit
       intro k hk
       rcases List.mem_cons.mp hk with rfl | hm
       · trivial
       · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
         trivial)

private theorem Progress.raw (h : Progress m m)
    (ok : stepStrand c env m s = .next n es) : Progress m n := by
  obtain ⟨live, ⟨x, hs, active⟩, room⟩ := stepStrand_next_shape ok
  have owed := h.queued x (List.mem_of_find?_eq_some hs)
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
  cases hp : x.pending with
  | cons p rest =>
    rw [hp] at owed
    simp only [hp] at ok
    exact h.pending (st := { x with steps := x.steps + 1, completed := false, pending := rest }) owed ok
  | nil =>
    cases mode : x.mode <;> simp only [hp, mode] at ok
    case run => exact h.row rfl ok
    case joining ids cells next =>
      split at ok
      · cases ok
      · split at ok
        · rename_i b hr
          have g := (h.emit s (ids.map EvKind.join) (by
            intro k hk
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
            trivial)).reduceAll hr
          split at ok
          · rename_i d hj
            cases ok
            apply Progress.empty
            · exact ((g.results hj).exitAll _ _).store _
            · rw [gotoPending]
          · cases ok
        · cases ok
    case host k dest writes next produced =>
      split at ok
      · cases ok
      · split at ok
        · rename_i _ hw
          cases ok
          exact ((h.emit s [.hostResume k] (by simp [Quiet])).write hw).empty (by rw [gotoPending])
        · cases ok
    case atomic => exact h.atomic rfl ok

private theorem Progress.step (h : Progress a m) (ok : stepBy c env m s = some n) :
    Progress a n := by
  obtain ⟨b, eff, raw⟩ := stepBy_next ok
  simp only [stepBy, raw] at ok
  split at ok
  · cases ok
    have g := h.trans (h.current.raw raw)
    exact ⟨g.trace, g.members, g.keeps, g.queued, g.ended⟩
  · cases ok

private theorem Progress.mark (h : Progress m n) : Progress m (n.markHost m.trace.size) := by
  obtain ⟨events, eq⟩ := h.trace
  have tr := Machine.markHost_append eq.symm
  refine ⟨⟨_, tr.symm⟩, h.members, h.keeps, h.queued, ?_⟩
  intro e he o r life
  rw [tr] at he
  rcases List.mem_append.mp he with old | new
  · exact h.ended e (by rw [← eq]; exact List.mem_append_left _ old) o r life
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp new
    exact h.ended v (by rw [← eq]; exact List.mem_append_right _ hv) o r life

private theorem Progress.commitStep (h : Progress a m) (eff : List Effect) :
    Progress a (commit m eff) :=
  ⟨h.trace, h.members, h.keeps, h.queued, h.ended⟩

private theorem Progress.production (h : Progress m m) (ok : produceStep env m s = some n) :
    Progress m n := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  rename_i t get
  split at ok <;> try contradiction
  rename_i k dest writes next mode
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i b made
  unfold produce at made
  generalize hw : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok u =>
    change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
    cases made
    cases ok
    let ws := (writes.map t.reached).zip (env.inputs.hostWrites t.origin k)
    have g := ((h.emit s [.hostProduce k (env.inputs.hostOutcome t.origin k)
      (ws.map Prod.snd)] (by simp [Quiet])).writes hw).mark
    have q := g.keeps.queued (h.queued t (List.mem_of_find?_eq_some get))
    apply Progress.commitStep
    apply Progress.install
    · exact g
    · exact q

private theorem Progress.termination (h : Progress m m) (ok : terminateStep env m = some n) :
    Progress m n := by
  unfold terminateStep at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  refine ⟨?_, h.members, h.keeps, h.queued, ?_⟩
  · simp only [commit]
    split
    · rw [Array.toList_push]
      exact ⟨_, rfl⟩
    · exact h.trace
  · intro e he o r life
    simp only [commit] at he
    split at he
    · rw [Array.toList_push] at he
      rcases List.mem_append.mp he with old | new
      · exact h.ended e old o r life
      · obtain rfl := List.mem_singleton.mp new
        cases life
    · exact h.ended e he o r life

private theorem Progress.path (h : Progress a m) (path : Reaches c env m n) :
    Progress a n := by
  induction path with
  | refl => exact h
  | step _ _ _ src first _ ih =>
    apply ih
    cases src with
    | strand => exact h.step first
    | host =>
      simp only [stepAt] at first
      split at first <;> try contradiction
      exact h.trans (h.current.production first)
    | terminate =>
      simp only [stepAt] at first
      split at first <;> try contradiction
      exact h.trans (h.current.termination first)

private theorem initial (c : C) : Progress (Machine.start c) (Machine.start c) :=
  ⟨⟨[], by simp⟩, fun _ hx => hx, .refl _, by simp [Machine.start, Queued], by simp [Machine.start]⟩

/-! ## Earlier accesses keep their classification -/

private theorem Progress.cleanup (here : Progress m m) (later : Progress m n) {p : Place}
    (life : ∃ e ∈ m.trace.toList, e.kind = .endOfLife o false)
    (hc : n.cleanupObject? p = some o) : m.cleanupObject? p = some o := by
  obtain ⟨e, he, eq⟩ := life
  obtain ⟨x, hx, zx, dx⟩ := here.ended e he o false eq
  obtain ⟨v, hv, zv, dv⟩ := later.keeps o x hx zx
  obtain ⟨dead, kind⟩ := dv dx
  have same :
      (n.obj? o).any (fun b => !b.live && b.handles == 0 && p == ⟨b.kind.root o, []⟩) =
      (m.obj? o).any (fun b => !b.live && b.handles == 0 && p == ⟨b.kind.root o, []⟩) := by
    rw [hv, hx]
    simp [dead, kind, zv, dx, zx]
  cases hr : p.root <;> simp only [Machine.cleanupObject?, hr] at hc ⊢
  all_goals try cases hc
  all_goals
    split at hc
    · rename_i yes
      cases hc
      rw [← same, ite_eq_left yes]
    · cases hc

private theorem Progress.access (here : Progress m m) (later : Progress m n)
    {i : Nat} {e : Event} {x : Access} (atIndex : m.trace[i]? = some e) (kind : e.kind = .access x)
    (ordinary : m.objectReleaseAt i = false) :
    n.trace[i]? = some e ∧ n.objectReleaseAt i = false := by
  obtain ⟨tail, ext⟩ := later.trace
  have lt : i < m.trace.toList.length := by
    simpa using (Array.getElem?_eq_some_iff.mp atIndex).1
  have still : n.trace[i]? = some e := by
    rw [← Array.getElem?_toList, ← ext, List.getElem?_append_left lt, Array.getElem?_toList, atIndex]
  have before : n.trace.toList.take i = m.trace.toList.take i := by
    rw [← ext, List.take_append_of_le_length (Nat.le_of_lt lt)]
  refine ⟨still, ?_⟩
  obtain ⟨y, k, origin, byHost⟩ := e
  change k = .access x at kind
  subst k
  obtain ⟨use, p, claim, update⟩ := x
  cases byHost <;> cases use <;> cases claim <;> cases update <;>
    simp only [Machine.objectReleaseAt, atIndex, still, before] at ordinary ⊢
  all_goals try rfl
  apply Bool.eq_false_iff.mpr
  intro cleanup
  cases hc : n.cleanupObject? p with
  | none => simp [hc] at cleanup
  | some q =>
    have prev : (m.trace.toList.take i).reverse.find? (·.strand == y) =
        some ⟨y, .endOfLife q false, origin, false⟩ := by simpa [hc] using cleanup
    have mem := List.mem_of_mem_take (List.mem_reverse.mp (List.mem_of_find?_eq_some prev))
    have old := Progress.cleanup here later ⟨_, mem, rfl⟩ hc
    simp [old, prev] at ordinary

variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}

private theorem covered (path : PassesThrough c env m u) (cover : CoveredIn V den m) :
    CoveredIn V den u := by
  have here := ((initial c).path path.1).current
  have later := here.path path.2
  intro i e x y k idx kind ordinary member pre
  obtain ⟨idx', ordinary'⟩ := Progress.access here later idx kind ordinary
  rcases cover i e x y k idx' kind ordinary' (later.members member) pre with own | ⟨apart, witness⟩
  · exact .inl own
  · exact .inr ⟨fun z l hz => apart z l (later.members hz), witness⟩

/-! ## Premises quantified over paths -/

private theorem appendPath (left : Reaches c env a u) (right : Reaches c env u m) :
    Reaches c env a m := by
  induction left with
  | refl => exact right
  | step _ _ _ _ first _ ih => exact .step _ _ _ _ first (ih right)

private theorem through (suffix : Reaches c env u m) (h : PassesThrough c env u n) :
    PassesThrough c env m n :=
  ⟨h.1, appendPath h.2 suffix⟩

private theorem taken (suffix : Reaches c env u m) (h : StepTaken c env u n s) :
    StepTaken c env m n s := by
  obtain ⟨start, next, step, rest⟩ := h
  exact ⟨start, next, step, appendPath rest suffix⟩

private theorem localRows (suffix : Reaches c env u m) (h : RowsStayLocalIn c env m) :
    RowsStayLocalIn c env u := by
  refine ⟨fun n x f fs t evs ctl step => h.1 n x f fs t evs ctl (taken suffix step),
    fun n v x k dest writes pt start step rest =>
      h.2.1 n v x k dest writes pt start step (appendPath rest suffix),
    fun n x f fs o header seen pt p step =>
      h.2.2.1 n x f fs o header seen pt p (taken suffix step), ?_⟩
  intro n x f fs o header seen pt b reads path hx mode frames len eval
  obtain ⟨sources, localReads⟩ :=
    h.2.2.2 n x f fs o header seen pt b reads (through suffix path) hx mode frames len eval
  exact ⟨fun step => sources (taken suffix step), localReads⟩

private theorem faithful (path : PassesThrough c env m u) (h : StepsFaithful c env J V den m) :
    StepsFaithful c env J V den u where
  covered := covered path h.covered
  sites := ⟨fun n x f fs t evs entries cells pt hp =>
      h.sites.1 n x f fs t evs entries cells pt (through path.2 hp),
    fun n x f fs t evs ctl y k hp =>
      h.sites.2.1 n x f fs t evs ctl y k (through path.2 hp),
    fun n hp => h.sites.2.2 n (through path.2 hp)⟩
  stayLocal := localRows path.2 h.stayLocal
  counted := fun n hp => h.counted n (through path.2 hp)

end MemberRestriction

open MemberRestriction in
theorem memberFactsRestrict : MemberFactsRestrict := by
  intro C P Q _ c env J V den T m facts u path
  refine {
    separation := facts.separation
    obligations := ?_
    permitted := facts.permitted
    values := facts.values
    inexhaustible := facts.inexhaustible
    reached := path.1
    faithful := faithful path facts.faithful
    lawful := fun n x f fs t evs entries cells pt cl hp =>
      facts.lawful n x f fs t evs entries cells pt cl (through path.2 hp)
    names := fun n y step => facts.names n y (taken path.2 step)
    sites := ?_
    resources := fun n hp => facts.resources n (through path.2 hp) }
  · rintro y k start ⟨before, s, reached, step, rest, born⟩
    exact facts.obligations y k start ⟨before, s, reached, step, appendPath rest path.2, born⟩
  · rintro b ⟨reached, lookup, mode, pending, frames, row, choice, step, rest⟩
    exact facts.sites b ⟨reached, lookup, mode, pending, frames, row, choice, step,
      appendPath rest path.2⟩

end Kernel
