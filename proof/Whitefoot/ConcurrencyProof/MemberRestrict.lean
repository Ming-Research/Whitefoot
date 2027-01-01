module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.MemberKinds

/-! # Restricting the member premises to an earlier machine

The trace grows, but cleanup classification also consults the object
table. A recorded end of life witnesses a dead object with zero handles
at every later lookup. Thus an access cannot become cleanup after the
prefix in which it occurred.

The walk over every kind of step (`StepWalk`) carries these facts and the
trace, which proves `StepsAppendToTheTrace` as well.
-/

@[expose] public section


namespace Kernel
namespace MemberRestriction

variable {P : Type} {a m n u : Machine P} {s : StrandId} {o : ObjId} {ob : Obj}

def ZeroHandles (m : Machine P) (o : ObjId) : Prop :=
  ∃ ob, m.obj? o = some ob ∧ ob.handles = 0

def Queued (m : Machine P) (ps : List Pending) : Prop :=
  ∀ o r, Pending.endOfLife o r ∈ ps → ZeroHandles m o

def Ended (m : Machine P) (o : ObjId) : Prop :=
  ∃ ob, m.obj? o = some ob ∧ ob.handles = 0 ∧ ob.live = false

/-- Zero is permanent. After death the kind also stays fixed. Other
fields, such as the count of claims, are immaterial. -/
def Keeps (m n : Machine P) : Prop :=
  ∀ o ob, m.obj? o = some ob → ob.handles = 0 →
    ∃ v, n.obj? o = some v ∧ v.handles = 0 ∧
      (ob.live = false → v.live = false ∧ v.kind = ob.kind)

structure Progress (m n : Machine P) : Prop where
  trace : m.trace.toList <+: n.trace.toList
  ordered : NoneTaken n → NoneTaken m
  keeps : Keeps m n
  queued : ∀ st ∈ n.strands, Queued n st.pending
  ended : ∀ e ∈ n.trace.toList, ∀ o r, e.kind = .endOfLife o r → Ended n o

theorem Keeps.refl (m : Machine P) : Keeps m m :=
  fun _ ob ho hz => ⟨ob, ho, hz, fun hd => ⟨hd, rfl⟩⟩

theorem Keeps.trans (h : Keeps a m) (g : Keeps m n) : Keeps a n := by
  intro o ob ho hz
  obtain ⟨v, hv, zv, dv⟩ := h o ob ho hz
  obtain ⟨w, hw, zw, dw⟩ := g o v hv zv
  exact ⟨w, hw, zw, fun d => ⟨(dw (dv d).1).1, (dw (dv d).1).2.trans (dv d).2⟩⟩

theorem Keeps.queued (h : Keeps m n) {ps : List Pending} (q : Queued m ps) :
    Queued n ps := by
  intro o r hp
  obtain ⟨ob, ho, hz⟩ := q o r hp
  obtain ⟨v, hv, zv, _⟩ := h o ob ho hz
  exact ⟨v, hv, zv⟩

theorem Queued.append {ps qs : List Pending} (hp : Queued m ps) (hq : Queued m qs) :
    Queued m (ps ++ qs) := by
  intro o r h
  exact (List.mem_append.mp h).elim (hp o r) (hq o r)

theorem Progress.current (h : Progress a m) : Progress m m :=
  ⟨⟨[], by simp⟩, id, .refl _, h.queued, h.ended⟩

theorem Progress.trans (h : Progress a m) (g : Progress m n) : Progress a n :=
  ⟨h.trace.trans g.trace, fun clean => h.ordered (g.ordered clean), h.keeps.trans g.keeps,
    g.queued, g.ended⟩

theorem Progress.store (h : Progress a m) (t : Store) : Progress a { m with store := t } :=
  ⟨h.trace, h.ordered, h.keeps, h.queued, h.ended⟩

theorem Progress.dropActivation (h : Progress a m) (act : ActId) :
    Progress a (m.dropActivation act) :=
  ⟨h.trace, h.ordered, h.keeps, h.queued, h.ended⟩

theorem Progress.counts (h : Progress a m) (y : StrandId) (c : Counts) :
    Progress a (m.setCounts y c) :=
  ⟨h.trace, h.ordered, h.keeps, h.queued, h.ended⟩

theorem Progress.finish (h : Progress a m) (v : List Held) :
    Progress a { m with ended := some v } :=
  ⟨h.trace, h.ordered, h.keeps, h.queued, h.ended⟩

theorem Progress.install (h : Progress a m) {st : Strand P} (q : Queued m st.pending) :
    Progress a (m.setStrand st) := by
  refine ⟨h.trace, h.ordered, h.keeps, ?_, h.ended⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split
  · exact q
  · exact h.queued y hy

theorem Progress.empty (h : Progress a m) {st : Strand P} (hp : st.pending = []) :
    Progress a (m.setStrand st) := by
  apply h.install
  simp [hp, Queued]

theorem Progress.more (h : Progress a m) {st : Strand P} (hp : st.pending = []) :
    Progress a { m with strands := m.strands ++ [st] } := by
  refine ⟨h.trace, h.ordered, h.keeps, ?_, h.ended⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.queued x hx
  · obtain rfl := List.mem_singleton.mp hx
    simp [hp, Queued]

theorem Progress.member (h : Progress a m) (p : StrandId × MemberKey) :
    Progress a { m with members := m.members ++ [p] } :=
  ⟨h.trace, fun clean => h.ordered ⟨clean.1, fun x hx => clean.2 x (List.mem_append_left _ hx)⟩, h.keeps, h.queued, h.ended⟩

/-! ## Emitted events -/

def Quiet : EvKind → Prop
  | .endOfLife _ _ => False
  | _ => True

theorem Progress.emitOf (h : Progress a m) (s : StrandId) (ks : List EvKind)
    (life : ∀ k ∈ ks, ∀ o r, k = .endOfLife o r → Ended m o) :
    Progress a (m.emit s ks) := by
  unfold Machine.emit
  split
  · refine ⟨h.trace.trans ?_, h.ordered, h.keeps, h.queued, ?_⟩
    · simp only [Array.toList_append]
      exact ⟨_, rfl⟩
    · intro e he o r eq
      simp only [Array.toList_append, List.mem_append] at he
      rcases he with old | new
      · exact h.ended e old o r eq
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp new
        exact life k hk o r eq
  · exact ⟨h.trace, h.ordered, h.keeps, h.queued, h.ended⟩

theorem Progress.emit (h : Progress a m) (s : StrandId) (ks : List EvKind)
    (quiet : ∀ k ∈ ks, Quiet k) : Progress a (m.emit s ks) := by
  apply h.emitOf
  rintro k hk o r rfl
  exact False.elim (quiet _ hk)

private theorem quiet {ks : List EvKind} (h : ∀ k ∈ ks, k.endsLife = false) : ∀ k ∈ ks, Quiet k := by
  intro k hk
  have e := h k hk
  cases k with
  | endOfLife o r => simp [EvKind.endsLife] at e
  | _ => trivial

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

theorem Progress.objects (h : Progress a m) (k : Keeps m n)
    (trace : n.trace = m.trace) (strands : n.strands = m.strands)
    (members : n.members = m.members) (retired : n.retiredOverlap = m.retiredOverlap) : Progress a n := by
  refine ⟨by rw [trace]; exact h.trace, by unfold NoneTaken; rw [members, retired]; exact h.ordered, h.keeps.trans k, ?_, ?_⟩
  · intro st hs
    rw [strands] at hs
    exact k.queued (h.queued st hs)
  · intro e he o r eq
    rw [trace] at he
    obtain ⟨ob, ho, hz, hd⟩ := h.ended e he o r eq
    obtain ⟨v, hv, zv, dv⟩ := k o ob ho hz
    exact ⟨v, hv, zv, (dv hd).1⟩

theorem Progress.update (h : Progress a m) (ho : m.obj? o = some ob) (v : Obj)
    (keep : ob.handles = 0 → v.handles = 0 ∧
      (ob.live = false → v.live = false ∧ v.kind = ob.kind)) :
    Progress a (m.setObj o v) := by
  refine h.objects ?_ rfl rfl rfl rfl
  intro q x hx hz
  refine ⟨_, lookupSet hx v, ?_⟩
  by_cases same : q = o
  · subst q
    have eq := Option.some.inj (hx.symm.trans ho)
    subst x
    simpa using keep hz
  · simp [same, hz]

theorem Progress.positive (h : Progress a m) (ho : m.obj? o = some ob)
    (pos : ob.handles ≠ 0) (v : Obj) : Progress a (m.setObj o v) :=
  h.update ho v (fun z => (pos z).elim)

theorem Progress.claims (h : Progress a m) (as : List Access) :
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

theorem Progress.write (h : Progress a m) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m s hs p v = .ok n) : Progress a n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok
    apply (h.store _).emit
    exact quiet (StepWalk.quietRows _)
  · cases ok

theorem Progress.writes (h : Progress a m) {hs : List ObjId} {ps : List (Place × Held)}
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

theorem Progress.create (h : Progress a m) {hs : List ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : Kernel.create m s hs o k w v p = .ok n) : Progress a n := by
  let t := m.store.setRoot (k.root o) (some (.owned v))
  let b : Machine P :=
    { m with store := t, objects := m.objects ++ [(o, { kind := k, handles := 1 })],
             walks := m.walks ++ [(o, w)] }
  have hb : Progress a b := by
    refine h.objects ?_ rfl rfl rfl rfl
    intro q x hx hz
    refine ⟨x, ?_, hz, fun d => ⟨d, rfl⟩⟩
    unfold Machine.obj? at hx ⊢
    cases hf : m.objects.find? (·.1 == q) with
    | none => simp [hf] at hx
    | some pair => simpa [b, List.find?_append, hf] using hx
  exact (hb.emit s [.create o, .access { kind := .write, place := ⟨k.root o, []⟩ }]
    (by simp [Quiet])).write ok

theorem Progress.share (h : Progress a m) {hs : List ObjId} {p : Place}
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

theorem Progress.beginAtomic (h : Progress a m)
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

theorem Progress.endOne (h : Progress a m) (ok : endHandle m s o r = .ok (n, ps)) :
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

theorem Progress.endMany (h : Progress a m) (ok : endHandles m s os = .ok (n, ps)) :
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

theorem Progress.complete (h : Progress a m)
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

theorem Progress.close (h : Progress a m) {hs : List ObjId} {p d : Place}
    (ok : Kernel.close m s hs p d = .ok (n, ps)) : Progress a n ∧ Queued n ps := by
  simp only [Kernel.close] at ok
  split at ok
  · rename_i x t _ _ _ _
    exact ((h.store t).emit s [.access { kind := .consume, place := p }, .close x]
      (by simp [Quiet])).endOne ok
  · cases ok
  · cases ok

theorem Progress.release (h : Progress a m) {w : Owned → List ObjId} {p : Place}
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

theorem Progress.life (h : Progress a m) (hz : ZeroHandles m o)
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

theorem Progress.pending (h : Progress m m) {st : Strand P} {p : Pending} {es : List Effect}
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
      have g := (h.emit st.id (activationEnd m act) (quiet (StepWalk.quietExit _ _))).dropActivation act
      exact g.install (g.keeps.queued tail)

/-! ## Launches and joins -/

theorem Progress.launch (h : Progress a m) (s y : StrandId) (site : Nat)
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
      · exact quiet (StepWalk.quietArgs _ args) _ hb

theorem Progress.inOrder (h : Progress a m) (y : StrandId) (site i : Nat)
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

theorem Progress.reduce (h : Progress a m) {reach : StrandReach} {acts : List ActId}
    {cl : CellPart} (ok : reduceCell m s reach acts cl = .ok n) : Progress a n := by
  let reads := acts.map fun act => EvKind.access { kind := .read, place := cl.copy act }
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

theorem Progress.reduceAll (h : Progress a m) {reach : StrandReach} {acts : List ActId}
    {i : Nat} {cells : List Cell} (ok : reduceCells m s reach acts i cells = .ok n) :
    Progress a n :=
  reduceCells_keeps (R := Progress a) ok
    (fun ks reads => h.emit s ks fun k hk => by
      obtain ⟨_, _, _, rfl⟩ := reads k hk
      trivial)
    (fun _ _ _ _ g first => g.reduce first)

theorem Progress.results (h : Progress a m) {reach : StrandReach} {ids : List StrandId}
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

/-! ## A committed step -/

theorem Progress.set (h : Progress a m) {st : Strand P} (owes : NoLifeOwed st.pending) :
    Progress a (m.setStrand st) :=
  h.install fun _ _ hp => absurd hp (owes _ _)

/-! ## The host's steps -/

theorem Progress.mark (h : Progress a m) : Progress a (m.markHost a.trace.size) := by
  obtain ⟨events, eq⟩ := h.trace
  have tr := Machine.markHost_append eq.symm
  refine ⟨⟨_, tr.symm⟩, h.ordered, h.keeps, h.queued, ?_⟩
  intro e he o r life
  rw [tr] at he
  rcases List.mem_append.mp he with old | new
  · exact h.ended e (by rw [← eq]; exact List.mem_append_left _ old) o r life
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp new
    exact h.ended v (by rw [← eq]; exact List.mem_append_right _ hv) o r life

theorem Progress.termination (h : Progress a m) (v : Held) :
    Progress a { m with ended := some [v], endedByHost := true,
                        trace := if m.record then m.trace.push
                          { strand := [], kind := .hostTermination v, origin := [], byHost := true } else m.trace } := by
  refine ⟨?_, h.ordered, h.keeps, h.queued, ?_⟩
  · show a.trace.toList <+: (if m.record then m.trace.push _ else m.trace).toList
    split
    · rw [Array.toList_push]
      exact h.trace.trans (List.prefix_append _ _)
    · exact h.trace
  · intro e he o r life
    change e ∈ (if m.record then m.trace.push _ else m.trace).toList at he
    split at he
    · rw [Array.toList_push] at he
      rcases List.mem_append.mp he with old | new
      · exact h.ended e old o r life
      · obtain rfl := List.mem_singleton.mp new
        cases life
    · exact h.ended e he o r life

/-- Retiring private records cannot erase a choice to overlap. -/
theorem Progress.retire (h : Progress a m) (g : GuardAttempt P) : Progress a (g.retire m) := by
  refine ⟨h.trace, ?_, h.keeps, ?_, h.ended⟩
  · intro clean
    have flags : (m.retiredOverlap || m.members.any (fun x => g.child x.1 && x.2.taken)) = false :=
      (Bool.or_eq_false_iff.mp clean.1).1
    simp only [Bool.or_eq_false_iff] at flags
    refine h.ordered ⟨flags.1, ?_⟩
    intro x hx
    cases hit : g.child x.1 with
    | false =>
      apply clean.2 x
      change x ∈ m.members.filter (fun y => !g.child y.1)
      exact List.mem_filter.mpr ⟨hx, by simp [hit]⟩
    | true =>
      cases taken : x.2.taken with
      | false => rfl
      | true =>
        have yes : m.members.any (fun y => g.child y.1 && y.2.taken) = true :=
          List.any_eq_true.mpr ⟨x, hx, by simp [hit, taken]⟩
        exact absurd yes (by simp [flags.2])
  · intro z hz
    change z ∈ m.strands.filter (fun y => !g.child y.id) at hz
    exact h.queued z (List.mem_filter.mp hz).1

theorem Progress.guardReturn (h : Progress a m) {st : Strand P} {g : GuardAttempt P}
    {order : List StrandId} {eff es : List Effect} (empty : st.pending = [])
    (ok : finishGuard order eff m st g = .next n es) : Progress a n := by
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads test
    have cleared := (h.store (m.store.setRoot g.result none)).emit st.id (g.resultEvents reads) (by
      intro k hk
      rcases List.mem_append.mp hk with read | endResult
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp read
        trivial
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at endResult
        rcases endResult with rfl | rfl <;> trivial)
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      refine Progress.empty ?_ empty
      apply cleared.emit
      intro k hk
      obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of hk
      trivial
    · let v := ({ m with store := m.store.setRoot g.result none } : Machine P).emit st.id
        (g.resultEvents reads)
      by_cases ready : g.canRetire v st.id = true
      · rw [ite_eq_left ready] at ok
        cases ok
        refine Progress.empty (cleared.retire g) ?_
        exact empty
      · rw [ite_eq_right ready] at ok
        cases ok

variable {C : Type} [Code C P] {c : C} {env : Env}

/-- `Progress` is closed under every operation a step composes. -/
private theorem progressWalk (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Progress (P := P)) where
  pending := by
    intro a n x st p es h hs ok _ hp _ _ _ _
    have owed := h.queued x (List.mem_of_find?_eq_some hs)
    rw [hp] at owed
    exact h.pending owed ok
  row := by
    intro a r code t evs ctl y stamp h _ _
    exact ((h.store t).emit y _ (quiet (StepWalk.quietStamped stamp evs))).claims _
  set := fun h _ _ owes _ _ _ _ _ => h.set owes
  emit := fun h q _ => h.emit _ _ (quiet (EvKind.endsLife_of_touches q))
  ended := fun h => h.finish _
  drop := fun h _ _ => h.dropActivation _
  write := fun h ok _ => h.write ok
  guardReturn := by
    intro a m n x st g f eff es h _ _ _ _ _ empty _ _ _ _ _ _ _ ok
    exact h.guardReturn empty ok
  counts := fun h _ _ _ _ => h.counts _ _
  call := fun h _ _ => ((h.store _).emit _ _ (quiet (StepWalk.quietArgs _ _))).counts _ _
  start := by
    intro a m y o entry args dest walk h _ _ _
    apply Progress.emit
    · apply Progress.counts
      apply (h.store _).more
      rfl
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hb
      · trivial
      · exact quiet (StepWalk.quietArgs _ args) _ hb
  launch := fun h _ _ => h.launch _ _ _ _ _ _ _
  inOrder := fun h _ _ => h.inOrder _ _ _ _
  create := fun h _ ok _ _ _ => (h.create ok).counts _ _
  share := fun h ok _ _ => h.share ok
  close := by
    intro a m n y hs h d pend x st hm ok _ _ hp _ _ _ _ _ _ _
    obtain ⟨g, q⟩ := hm.close ok
    exact g.install (by rw [hp]; exact q)
  begin := fun h ok _ => h.beginAtomic ok
  complete := by
    intro a m n y os pend x st hm ok _ _ hp _ _ _ _ _
    obtain ⟨g, q⟩ := hm.complete ok
    exact g.install (by rw [hp]; exact q)
  reduce := fun h ok _ => h.reduceAll ok
  results := fun h ok _ => h.results ok
  commit := fun h => ⟨h.trace, h.ordered, h.keeps, h.queued, h.ended⟩
  note := fun h => ⟨h.trace, h.ordered, h.keeps, h.queued, h.ended⟩

/-- `Progress` is closed under what the host's steps compose. -/
private theorem progressHost (s : StrandId) : HostWalk s (Progress (P := P)) where
  mark := fun h => h.mark
  produced := by
    intro a m x md here h hs _ _
    exact h.install (h.keeps.queued (here.queued x (List.mem_of_find?_eq_some hs)))
  hostEnded := fun h => h.termination _

theorem Progress.step (h : Progress a m) {s : StrandId} (ok : stepBy c env m s = some n) :
    Progress a n :=
  h.trans ((progressWalk c env s).step h.current ok)

theorem Progress.source (h : Progress a m) {src : StepSource} (ok : stepAt c env m src = some n) :
    Progress a n :=
  h.trans ((progressWalk c env src.concerns).source (progressHost src.concerns) h.current ok)

theorem Progress.path (h : Progress a m) (path : Reaches c env m n) :
    Progress a n := by
  induction path with
  | refl => exact h
  | step _ _ _ _ first _ ih => exact ih (h.source first)

private theorem initial (c : C) : Progress (Machine.start c) (Machine.start c) :=
  ⟨⟨[], by simp⟩, id, .refl _, by simp [Machine.start, Machine.startAt, Queued],
    fun _ he o r k => absurd k (Machine.start_event_keeps he o r)⟩

/-! ## Earlier accesses keep their classification -/

theorem Progress.cleanup (here : Progress m m) (later : Progress m n) {p : Place}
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

theorem Progress.access (here : Progress m m) (later : Progress m n)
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
  obtain ⟨use, p, claim, update, deferred⟩ := x
  cases byHost <;> cases use <;> cases claim <;> cases update <;> cases deferred <;>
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

/-- The steps on the way to an earlier machine are among those on the way to a
later one, so where the later ones name only their frames' places, so do the
earlier. -/
theorem localRows (suffix : Reaches c env u m) (h : RowsStayLocalIn c env m) :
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

/-- The steps to an earlier machine are among those to a later one. -/
theorem rowsKeptBy {kept : Machine P → StrandId → ObjId → Prop} (path : Reaches c env u m)
    (h : RowsKeptBy kept c env m) : RowsKeptBy kept c env u :=
  ⟨fun m₀ st f callers s' evs ctl step => h.1 m₀ st f callers s' evs ctl (taken path step),
    fun m₀ st f callers o hd seen next b reads step =>
      h.2 m₀ st f callers o hd seen next b reads (taken path step)⟩

/-- A shorter horizon has fewer launches and fewer members, so the layers at a
later one serve it. -/
theorem layersBack {origin : StrandId} {p : Place}
    (h : FrozenBorrow.Order.Layers c env V den m origin p) (path : PassesThrough c env m u) :
    FrozenBorrow.Order.Layers c env V den u origin p := by
  intro b y z k l site left right ne hy hz pre
  have sub : u.members ⊆ m.members := (((initial c).path path.1).current.path path.2).members
  have later : b.Occurs c env m := by
    obtain ⟨r, look, mode, pending, frame, row, taken, step, tail⟩ := site
    exact ⟨r, look, mode, pending, frame, row, taken, step, appendPath tail path.2⟩
  rcases h b y z k l later left right ne (sub hy) (sub hz) pre with ⟨a, cov, over⟩ | rest
  · refine .inl ⟨a, ?_, over⟩
    rcases cov with own | ⟨outside, view⟩
    · exact .inl own
    · exact .inr ⟨fun x key mem => outside x key (sub mem), view⟩
  · exact .inr rest

/-- A shorter horizon keeps the route. -/
theorem supportedBack {actor : StrandId} {n : Machine P} {o : ObjId}
    (sup : FrozenBorrow.Order.Supported c env V den m n actor o) (path : PassesThrough c env m u) :
    FrozenBorrow.Order.Supported c env V den u n actor o := by
  obtain ⟨ls, held, layers⟩ := sup
  exact ⟨ls, held, fun l mem base => layersBack (layers l mem base) path⟩

/-- A shorter horizon also has fewer contexts, so the layers of a member's run
alone serve it. -/
theorem soloLayersBack {start n : Machine P} {y : StrandId}
    (h : SoloLayers c env V den start m n y) (path : PassesThrough c env m u) :
    SoloLayers c env V den start u n y := by
  intro st f fs store evs ctl look mode idle frames row
  refine (h st f fs store evs ctl look mode idle frames row).mono ?_
  rintro o ⟨ls, held, layers⟩
  refine ⟨ls, held, fun l mem base => ?_⟩
  have old := layers l mem base
  refine ⟨fun act name root x context =>
    old.localRoot act name root x (HandleOrder.context_kept path.1 path.2 context), old.ordinary, old.held, ?_⟩
  intro b z w k l' site
  obtain ⟨r, there, run, pending, frame, code, taken, step, tail⟩ := site
  exact old.layer b z w k l' ⟨r, there, run, pending, frame, code, taken, step, appendPath tail path.2⟩

/-- The premises on an execution's own steps hold at every machine it passed
through. -/
theorem faithful (path : PassesThrough c env m u) (h : StepsFaithful c env J V den m) :
    StepsFaithful c env J V den u where
  coverage := ⟨h.coverage.2 u path, fun n hp => h.coverage.2 n (through path.2 hp)⟩
  positions := h.positions
  sites := ⟨fun n x f fs t evs entries cells pt hp =>
      h.sites.1 n x f fs t evs entries cells pt (through path.2 hp),
    fun n x f fs t evs ctl y k hp =>
      h.sites.2.1 n x f fs t evs ctl y k (through path.2 hp),
    fun n hp => h.sites.2.2 n (through path.2 hp)⟩
  stayLocal := localRows path.2 h.stayLocal
  layered := (rowsKeptBy path.2 h.layered).mono fun _ _ _ sup => supportedBack sup path
  counted := fun n hp => h.counted n (through path.2 hp)
  firstFrame := fun n x f fs t evs ctl y k hp => h.firstFrame n x f fs t evs ctl y k (through path.2 hp)
  names := fun n y step => h.names n y (taken path.2 step)

end MemberRestriction

open MemberRestriction in
/-- Each step of an execution appends to the trace: the trace is one of the
things `Progress` keeps along every step from the start. -/
theorem stepsAppendToTheTrace : StepsAppendToTheTrace := by
  intro C P _ c env m n s reach ok
  exact (((initial c).path reach).current.step ok).trace

open MemberRestriction in
/-- The trace of a machine an execution reaches is a prefix of the trace of
every machine reached from it, by steps of strands and of the host. -/
theorem prefix_of_reaches {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    (start : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    m.trace.toList <+: n.trace.toList :=
  (((initial c).path start).current.path path).trace

open MemberRestriction in
/-- If no site was taken up to a machine, none was taken up to any
earlier machine of that execution. -/
theorem NoneTaken.before {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}
    (h : NoneTaken n) (start : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    NoneTaken m :=
  (((initial c).path start).current.path path).ordered h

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
    lawful := by
      intro n x f fs t evs entries cells pt cl hp mem run pending frame row listed
      obtain ⟨law, held, typed⟩ := facts.lawful n x f fs t evs entries cells pt cl
        (through path.2 hp) mem run pending frame row listed
      exact ⟨law, held, fun w st ids hw => typed w st ids (through path.2 hw)⟩
    sites := ?_
    resources := fun n hp => facts.resources n (through path.2 hp)
    soloHandles := fun y k start ⟨before, s, reached, step, rest, born⟩ =>
      facts.soloHandles y k start ⟨before, s, reached, step, appendPath rest path.2, born⟩ }
  · rintro y k start ⟨before, s, reached, step, rest, born⟩
    intro proved n solo
    obtain ⟨defined, rows, names, cover, layers⟩ :=
      facts.obligations y k start ⟨before, s, reached, step, appendPath rest path.2, born⟩ proved n solo
    exact ⟨defined, rows, names, cover, soloLayersBack layers path⟩
  · rintro b ⟨reached, lookup, mode, pending, frames, row, choice, step, rest⟩
    exact facts.sites b ⟨reached, lookup, mode, pending, frames, row, choice, step,
      appendPath rest path.2⟩

end Kernel
