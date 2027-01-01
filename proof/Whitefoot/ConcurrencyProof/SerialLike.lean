module

public import Whitefoot.ConcurrencyProof.SerialJoins
public import Whitefoot.ConcurrencyProof.FrameSample
public import Whitefoot.ConcurrencyProof.MemberEdits

/-!
# The parts of a step, at two adjacent levels

`Like` is what the machines of two adjacent levels share while a step builds
them: everything `LevelShared` names, the roots and activations outside a set
of roots, and the records of the strands no open site changes. Each operation
a step composes keeps it, and is defined below where it is defined above, if
the places it uses are outside the set (`Both`, `Work`). A write's place may be
known to be outside only where the write is admitted (`Admits`): a write that is
not admitted is defined in neither machine.
-/

@[expose] public section


namespace Kernel.SerialLike

open SerialJoins (hostKind)
open FrameReads (Reads reads_of_root written writeAlike)

variable {P : Type}

/-- `m` and `n` share what `LevelShared` names; they hold the same at the roots
in `Z`; the strands in `K` have the same record but for their steps; and `m`
has no strand for the members in `G`, which are those of the level `L`, and
holds their sites as executed in order. The step is of strand `S`. -/
structure Like (Z : Root → Prop) (K : StrandId → Prop) (G : StrandId → Bool) (L : Nat) (S : StrandId)
    (m n : Machine P) : Prop where
  recordL : m.record = true
  recordR : n.record = true
  ended : m.ended = n.ended ∧ m.endedByHost = n.endedByHost
  taken : m.shared = n.shared ∧ m.hostDone = n.hostDone ∧ m.ends = n.ends
  objects : ∀ o, m.obj? o = n.obj? o
  walks : ∀ o, m.walk? o = n.walk? o
  counts : ∀ o, m.counts o = n.counts o
  history : (Kernel.history m.trace).map Event.proj = (Kernel.history n.trace).map Event.proj
  roots : ∀ x, Z x → m.store.root? x = n.store.root? x
  live : ∀ x, Z x → m.store.rootExists x = n.store.rootExists x
  strands : ∀ t, K t → (m.strand? t).map Strand.bare = (n.strand? t).map Strand.bare
  gone : ∀ t, G t = true → m.strand? t = none
  members : ∀ x, x ∈ m.members ↔
    x ∈ n.members.map fun (y, k) => (y, { k with taken := k.taken && k.origin.length != L })
  level : ∀ t, n.levelMember L t = G t
  here : (n.strand? S).isSome = true

/-- A write of `p` under `hs` is admitted only where its root is in `Z`. -/
def Admits (Z : Root → Prop) (hs : List ObjId) (p : Place) : Prop :=
  ({ kind := .write, place := p } : Access).admitted hs = true → Z p.root

variable {Z : Root → Prop} {K : StrandId → Prop} {G : StrandId → Bool} {L : Nat} {S : StrandId}
  {m n : Machine P} {y o : StrandId} {hs : List ObjId}

/-- Where the operation is defined above, it is defined below and leaves the
machines alike. -/
inductive Both (Z : Root → Prop) (K : StrandId → Prop) (G : StrandId → Bool) (L : Nat) (S : StrandId) :
    Except String (Machine P) → Except String (Machine P) → Prop
  | error (x : Except String (Machine P)) (e : String) : Both Z K G L S x (.error e)
  | ok {m n : Machine P} (h : Like Z K G L S m n) : Both Z K G L S (.ok m) (.ok n)

/-- The same of an operation that leaves work, which is the same work. -/
inductive Work (Z : Root → Prop) (K : StrandId → Prop) (G : StrandId → Bool) (L : Nat) (S : StrandId) :
    Except String (Machine P × List Pending) → Except String (Machine P × List Pending) → Prop
  | error (x : Except String (Machine P × List Pending)) (e : String) : Work Z K G L S x (.error e)
  | ok {m n : Machine P} (h : Like Z K G L S m n) (ps : List Pending) : Work Z K G L S (.ok (m, ps)) (.ok (n, ps))

theorem Both.out {x y : Except String (Machine P)} (p : Both Z K G L S x y) :
    (∃ e, y = .error e) ∨ ∃ m n, Like Z K G L S m n ∧ x = .ok m ∧ y = .ok n := by
  cases p with
  | error _ e => exact .inl ⟨e, rfl⟩
  | ok h => exact .inr ⟨_, _, h, rfl, rfl⟩

theorem Work.out {x y : Except String (Machine P × List Pending)} (p : Work Z K G L S x y) :
    (∃ e, y = .error e) ∨ ∃ m n ps, Like Z K G L S m n ∧ x = .ok (m, ps) ∧ y = .ok (n, ps) := by
  cases p with
  | error _ e => exact .inl ⟨e, rfl⟩
  | ok h ps => exact .inr ⟨_, _, ps, h, rfl, rfl⟩

/-- What the operation gives below, from what it gives above. -/
theorem Both.lower {x y : Except String (Machine P)} (p : Both Z K G L S x y) {n : Machine P} (ok : y = .ok n) :
    ∃ m, x = .ok m ∧ Like Z K G L S m n := by
  subst ok
  cases p with
  | ok h => exact ⟨_, rfl, h⟩

theorem Work.lower {x y : Except String (Machine P × List Pending)} (p : Work Z K G L S x y) {n : Machine P}
    {ps : List Pending} (ok : y = .ok (n, ps)) : ∃ m, x = .ok (m, ps) ∧ Like Z K G L S m n := by
  subst ok
  cases p with
  | ok h => exact ⟨_, rfl, h⟩

/-! ## Events that are not the host's -/

theorem quiet_written (p : Place) (v : Held) : ∀ k ∈ written p v, hostKind k = false :=
  fun k hk => SerialJoins.quiet_write { kind := .write, place := p } p v k hk

theorem quiet_bind (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, hostKind k = false := by
  intro k hk
  obtain ⟨⟨_, v⟩, _, eq⟩ := List.mem_filterMap.mp hk
  cases ts : v.targets with
  | none => simp [ts] at eq
  | some _ =>
    simp only [ts, Option.map_some, Option.some.injEq] at eq
    subst eq
    rfl

theorem quiet_start (child : StrandId) (act : ActId) (args : List (String × Held)) :
    ∀ k ∈ EvKind.start child :: bindEvents act args, hostKind k = false := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · rfl
  · exact quiet_bind act args k hk

theorem quiet_end (m : Machine P) (acts : List ActId) :
    ∀ k ∈ acts.flatMap (activationEnd m), hostKind k = false := by
  intro k hk
  obtain ⟨act, _, hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  rfl

theorem quiet_one {k : EvKind} (h : hostKind k = false) : ∀ k' ∈ [k], hostKind k' = false := by
  intro k' hk
  rw [List.mem_singleton.mp hk]
  exact h

theorem quiet_two {k l : EvKind} (h : hostKind k = false) (g : hostKind l = false) :
    ∀ k' ∈ [k, l], hostKind k' = false := by
  intro k' hk
  rcases List.mem_cons.mp hk with rfl | hk
  · exact h
  · exact quiet_one g k' hk

private theorem none_host {y : StrandId} {ks : List EvKind} (quiet : ∀ k ∈ ks, hostKind k = false) :
    (FrameStep.emitted m y ks).filter Event.host = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  have q := quiet k hk
  simp only [hostKind, Event.host] at q ⊢
  simp [q]

theorem quiet_stamped (stamp : WindowStamp) (evs : List RowEvent) :
    ∀ k ∈ stamp.kinds evs, SerialJoins.hostKind k = false := by
  intro k hk
  rcases List.mem_append.mp hk with row | boundary
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp row
    cases e <;> rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp boundary
    rfl

namespace Like
variable (h : Like Z K G L S m n)
include h

/-! ## What the machines hold -/

theorem reads {p : Place} (z : Z p.root) : Reads n.store m.store p :=
  reads_of_root (h.roots _ z).symm (h.live _ z).symm

theorem get {p : Place} (z : Z p.root) : m.store.get? p = n.store.get? p := (h.reads z).get.symm

theorem origin (k : K y) : m.originOf y = n.originOf y := by
  have same := h.strands y k
  unfold Machine.originOf
  cases hm : m.strand? y with
  | none =>
    cases hn : n.strand? y with
    | none => rfl
    | some b => simp [hm, hn] at same
  | some a =>
    cases hn : n.strand? y with
    | none => simp [hm, hn] at same
    | some b =>
      rw [hm, hn] at same
      exact (congrArg Strand.origin (Option.some.inj same) :)

/-! ## Changes of one part -/

/-- Trace, binding ends and member notifications, where the host's events stay alike. -/
theorem trace {s t : Array Event} {a b : List Root} {u v : List (ActId × Place)}
    (same : (Kernel.history s).map Event.proj = (Kernel.history t).map Event.proj) :
    Like Z K G L S { m with trace := s, endedBindings := a, memberWindows := u }
      { n with trace := t, endedBindings := b, memberWindows := v } :=
  ⟨h.recordL, h.recordR, h.ended, h.taken, h.objects, h.walks, h.counts, same, h.roots, h.live, h.strands, h.gone,
    h.members, h.level, h.here⟩

theorem emitted {y' : StrandId} {ks ks' : List EvKind}
    (same : ((FrameStep.emitted m y ks).filter Event.host).map Event.proj =
      ((FrameStep.emitted n y' ks').filter Event.host).map Event.proj) :
    Like Z K G L S (m.emit y ks) (n.emit y' ks') := by
  rw [FrameStep.emit_eq m y ks h.recordL, FrameStep.emit_eq n y' ks' h.recordR]
  refine h.trace (u := (m.noteBindings ks).memberWindows) (v := (n.noteBindings ks').memberWindows) ?_
  have old := h.history
  unfold Kernel.history at old ⊢
  rw [FrameStep.trace_toList_append, FrameStep.trace_toList_append, List.filter_append, List.filter_append,
    List.map_append, List.map_append, old, same]

/-- Events of a strand that goes on under the same origin. -/
theorem emit (k : K y) (ks : List EvKind) : Like Z K G L S (m.emit y ks) (n.emit y ks) :=
  h.emitted (by unfold FrameStep.emitted; rw [h.origin k])

/-- Events that are not the host's, which the two may emit differently and of
different strands. -/
theorem quietBoth (y y' : StrandId) {ks ks' : List EvKind} (q : ∀ k ∈ ks, hostKind k = false)
    (q' : ∀ k ∈ ks', hostKind k = false) : Like Z K G L S (m.emit y ks) (n.emit y' ks') :=
  h.emitted (by rw [none_host q, none_host q'])

theorem quiet (y : StrandId) {ks ks' : List EvKind} (q : ∀ k ∈ ks, hostKind k = false)
    (q' : ∀ k ∈ ks', hostKind k = false) : Like Z K G L S (m.emit y ks) (n.emit y ks') :=
  h.quietBoth y y q q'

theorem store {s t : Store} (roots : ∀ x, Z x → s.root? x = t.root? x)
    (live : ∀ x, Z x → s.rootExists x = t.rootExists x) :
    Like Z K G L S { m with store := s } { n with store := t } :=
  ⟨h.recordL, h.recordR, h.ended, h.taken, h.objects, h.walks, h.counts, h.history, roots, live, h.strands, h.gone,
    h.members, h.level, h.here⟩

theorem setRoot (r : Root) (v : Option Held) :
    Like Z K G L S { m with store := m.store.setRoot r v } { n with store := n.store.setRoot r v } := by
  refine h.store (fun x z => ?_) fun x z => ?_
  · by_cases e : x = r
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
      exact h.roots x z
  · rw [FrameStep.rootExists_setRoot, FrameStep.rootExists_setRoot]
    exact h.live x z

/-- A place's new value is put below as above. -/
theorem put {p : Place} {v : Option Held} {t : Store} (z : Z p.root) (ok : n.store.put p v = some t) :
    ∃ s, m.store.put p v = some s ∧ Like Z K G L S { m with store := s } { n with store := t } := by
  obtain ⟨w, rfl, below⟩ := SerialJoins.put_like (h.roots _ z) ok
  exact ⟨_, below, h.setRoot _ _⟩

theorem bind (act : ActId) (args : List (String × Held)) :
    Like Z K G L S { m with store := bindArgs m.store act args } { n with store := bindArgs n.store act args } := by
  refine h.store (fun x z => FrameSample.bindArgs_same act args (h.roots x z)) fun x z => ?_
  by_cases mine : ∃ name, x = .binding act name
  · obtain ⟨name, rfl⟩ := mine
    rw [MemberEdits.bindArgs_exists_self, MemberEdits.bindArgs_exists_self]
  · have other : ∀ name, x ≠ .binding act name := fun name e => mine ⟨name, e⟩
    rw [MemberEdits.bindArgs_exists_other _ _ _ other, MemberEdits.bindArgs_exists_other _ _ _ other]
    exact h.live x z

theorem drop (act : ActId) : Like Z K G L S (m.dropActivation act) (n.dropActivation act) := by
  have base : Like Z K G L S { m with store := m.store.dropActivation act }
      { n with store := n.store.dropActivation act } := by
    refine h.store (fun x z => ?_) fun x z => ?_
    · exact ((h.reads (p := ⟨x, []⟩) z).drop act).get.symm
    · have same := ((h.reads (p := ⟨x, []⟩) z).drop act).exist
      simpa [Store.placeExists] using same.symm
  exact base.trace base.history

theorem drops (acts : List ActId) : Like Z K G L S (m.dropActivations acts) (n.dropActivations acts) := by
  induction acts generalizing m n with
  | nil => exact h
  | cons act acts ih => exact ih (h.drop act)

theorem setObj (x : ObjId) (v : Obj) : Like Z K G L S (m.setObj x v) (n.setObj x v) := by
  refine ⟨h.recordL, h.recordR, h.ended, h.taken, fun o => ?_, h.walks, h.counts, h.history, h.roots, h.live,
    h.strands, h.gone, h.members, h.level, h.here⟩
  by_cases e : o = x
  · rw [e, HeldLive.obj?_setObj_self, HeldLive.obj?_setObj_self, h.objects]
  · rw [FrameStep.obj?_setObj_other m v e, FrameStep.obj?_setObj_other n v e]
    exact h.objects o

theorem setCounts (x : StrandId) (v : Counts) : Like Z K G L S (m.setCounts x v) (n.setCounts x v) := by
  refine ⟨h.recordL, h.recordR, h.ended, h.taken, h.objects, h.walks, fun o => ?_, h.history, h.roots, h.live,
    h.strands, h.gone, h.members, h.level, h.here⟩
  by_cases e : o = x
  · rw [e, StepWalk.counts_setCounts, StepWalk.counts_setCounts]
  · rw [StepWalk.counts_setCounts_other m v e, StepWalk.counts_setCounts_other n v e]
    exact h.counts o

theorem noteLaunch (x : StrandId) (site : Nat) (pt : P) :
    Like Z K G L S (m.noteLaunch x site pt) (n.noteLaunch x site pt) :=
  ⟨h.recordL, h.recordR, h.ended, h.taken, h.objects, h.walks, h.counts, h.history, h.roots, h.live, h.strands,
    h.gone, h.members, h.level, h.here⟩

theorem noteClaims (xs : List Access) : Like Z K G L S (m.noteClaims xs) (n.noteClaims xs) := by
  unfold Machine.noteClaims
  induction xs generalizing m n with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [h.objects]
    split
    · split
      · exact h.setObj _ _
      · exact h
    · exact h

/-- The step's own strand, which each machine has. -/
theorem setStrand {a b : Strand P} (same : a.bare = b.bare) (own : b.id = S) (k : K S) :
    Like Z K G L S (m.setStrand a) (n.setStrand b) := by
  have id : a.id = b.id := (congrArg Strand.id same :)
  have hn : (n.strand? b.id).isSome = true := by
    rw [own]
    exact h.here
  have hm : (m.strand? a.id).isSome = true := by
    have both := congrArg Option.isSome (h.strands S k)
    rw [Option.isSome_map, Option.isSome_map, h.here] at both
    rw [id, own]
    exact both
  obtain ⟨a₀, ha⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨b₀, hb⟩ := Option.isSome_iff_exists.mp hn
  refine ⟨h.recordL, h.recordR, h.ended, h.taken, h.objects, h.walks, h.counts, h.history, h.roots, h.live,
    fun t k => ?_, fun t g => ?_, h.members, h.level, ?_⟩
  · by_cases e : t = a.id
    · rw [e, FrameStep.strand?_setStrand_self m rfl ha, id, FrameStep.strand?_setStrand_self n rfl hb]
      exact congrArg some same
    · rw [FrameStep.strand?_setStrand_other m e, FrameStep.strand?_setStrand_other n (by rw [← id]; exact e)]
      exact h.strands t k
  · have e : t ≠ a.id := by
      rintro rfl
      rw [h.gone _ g] at ha
      cases ha
    rw [FrameStep.strand?_setStrand_other m e]
    exact h.gone t g
  · rw [← own, FrameStep.strand?_setStrand_self n rfl hb]
    rfl

/-- A strand a launch adds, which is no member of the level `L`. -/
theorem push (b : Strand P) (free : G b.id = false) :
    Like Z K G L S { m with strands := m.strands ++ [b] } { n with strands := n.strands ++ [b] } := by
  have grown : ∀ (w : Machine P) (t : StrandId),
      ({ w with strands := w.strands ++ [b] } : Machine P).strand? t = (w.strand? t).or ([b].find? (·.id == t)) :=
    fun w t => List.find?_append
  refine ⟨h.recordL, h.recordR, h.ended, h.taken, h.objects, h.walks, h.counts, h.history, h.roots, h.live,
    fun t k => ?_, fun t g => ?_, h.members, h.level, ?_⟩
  · have same := h.strands t k
    rw [grown, grown]
    cases hm : m.strand? t <;> cases hn : n.strand? t <;> simp [hm, hn] at same ⊢
    exact same
  · have ne : b.id ≠ t := by
      rintro rfl
      rw [free] at g
      cases g
    rw [grown, h.gone t g]
    simp [ne]
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.here
    rw [grown, hx]
    rfl

/-- The record of a member that is not taken, or whose site is of another
level. -/
theorem key (z : StrandId) (k : MemberKey) (other : k.taken = true → k.origin.length ≠ L) :
    Like Z K G L S { m with members := m.members ++ [(z, k)] } { n with members := n.members ++ [(z, k)] } := by
  have keeps : ({ k with taken := k.taken && k.origin.length != L } : MemberKey) = k := by
    obtain ⟨a, b, c, t⟩ := k
    cases t with
    | false => rfl
    | true => simp [other rfl]
  have off : (k.taken && k.origin.length == L) = false := by
    cases t : k.taken with
    | false => rfl
    | true => simp [other t]
  refine ⟨h.recordL, h.recordR, h.ended, h.taken, h.objects, h.walks, h.counts, h.history, h.roots, h.live,
    h.strands, h.gone, fun x => ?_, fun t => ?_, h.here⟩
  · show x ∈ m.members ++ [(z, k)] ↔ x ∈ (n.members ++ [(z, k)]).map _
    rw [List.map_append, List.mem_append, List.mem_append, h.members x]
    simp only [List.map_cons, List.map_nil, keeps]
  · show (n.members ++ [(z, k)]).any _ = _
    rw [List.any_append, ← h.level t]
    simp only [Machine.levelMember, List.any_cons, List.any_nil, Bool.and_assoc, off, Bool.and_false,
      Bool.or_false]

/-- An object a step creates, with its walk. -/
theorem object (x : ObjId) (ob : Obj) (w : Owned → List ObjId) :
    Like Z K G L S { m with objects := m.objects ++ [(x, ob)], walks := m.walks ++ [(x, w)] }
      { n with objects := n.objects ++ [(x, ob)], walks := n.walks ++ [(x, w)] } := by
  refine ⟨h.recordL, h.recordR, h.ended, h.taken, fun o => ?_, fun o => ?_, h.counts, h.history, h.roots, h.live,
    h.strands, h.gone, h.members, h.level, h.here⟩
  · have old := h.objects o
    unfold Machine.obj? at old ⊢
    simp only [List.find?_append, Option.map_or, old]
  · have old := h.walks o
    unfold Machine.walk? at old ⊢
    simp only [List.find?_append, Option.map_or, old]

theorem finish (v : List Held) : Like Z K G L S { m with ended := some v } { n with ended := some v } :=
  ⟨h.recordL, h.recordR, ⟨rfl, h.ended.2⟩, h.taken, h.objects, h.walks, h.counts, h.history, h.roots, h.live,
    h.strands, h.gone, h.members, h.level, h.here⟩

theorem commit (e : List Effect) : Like Z K G L S (Kernel.commit m e) (Kernel.commit n e) :=
  ⟨h.recordL, h.recordR, h.ended, ⟨by simp only [Kernel.commit, h.taken.1],
    by simp only [Kernel.commit, h.taken.2.1], by simp only [Kernel.commit, h.taken.2.2]⟩, h.objects, h.walks,
    h.counts, h.history, h.roots, h.live, h.strands, h.gone, h.members, h.level, h.here⟩

omit h in
/-- Which events the host made is not shown by the history. -/
theorem mark_history (u : Machine P) (k : Nat) :
    (Kernel.history (u.markHost k).trace).map Event.proj = (Kernel.history u.trace).map Event.proj := by
  have marked : ∀ l : List Event,
      ((l.map fun e => { e with byHost := true }).filter Event.host).map Event.proj =
        (l.filter Event.host).map Event.proj := by
    intro l
    rw [List.filter_map, List.map_map]
    rfl
  unfold Kernel.history
  simp only [Machine.markHost, Array.toList_append, Array.toList_map, Array.toList_extract,
    List.extract_eq_take_drop, ← Array.length_toList, List.drop_zero, Nat.sub_zero]
  rw [List.filter_append, List.map_append, marked, ← List.map_append, ← List.filter_append,
    List.take_of_length_le (l := u.trace.toList.drop k) (by rw [List.length_drop]; exact Nat.le_refl _),
    List.take_append_drop]

theorem mark (j k : Nat) : Like Z K G L S (m.markHost j) (n.markHost k) :=
  h.trace (u := m.memberWindows) (v := n.memberWindows) (by
    have a := mark_history m j
    have b := mark_history n k
    unfold Machine.markHost at a b
    exact a.trans (h.history.trans b.symm))

/-! ## Operations on places and objects -/

theorem write {p : Place} (z : Admits Z hs p) (v : Held) :
    Both Z K G L S (lifecycleWrite m y hs p v) (lifecycleWrite n y hs p v) := by
  cases ok : lifecycleWrite n y hs p v with
  | error e => exact .error _ _
  | ok n' =>
    simp only [lifecycleWrite] at ok ⊢
    split at ok
    · rename_i t defined put
      cases ok
      have at_ : Z p.root := z (Bool.and_eq_true_iff.mp defined).2
      obtain ⟨s, below, like⟩ := h.put at_ put
      have defined' := (h.reads at_).defined (acc := { kind := .write, place := p }) defined
      rw [defined', below]
      exact .ok (like.quiet y (quiet_written p v) (quiet_written p v))
    · cases ok

theorem writes {ps : List (Place × Held)} (z : ∀ x ∈ ps, Admits Z hs x.1) :
    Both Z K G L S (writePairs m y hs ps) (writePairs n y hs ps) := by
  induction ps generalizing m n with
  | nil => exact .ok h
  | cons p ps ih =>
    obtain ⟨q, v⟩ := p
    simp only [Kernel.writePairs]
    rcases (h.write (y := y) (z _ List.mem_cons_self) v).out with ⟨_, er⟩ | ⟨_, _, he, hl, hr⟩
    · simp only [er]
      exact .error _ _
    · simp only [hl, hr]
      exact ih he fun x hx => z x (List.mem_cons_of_mem _ hx)

theorem create {d : Place} (z : Admits Z hs d) (x : ObjId) (kind : ObjKind) (w : Owned → List ObjId) (v : Owned) :
    Both Z K G L S (Kernel.create m y hs x kind w v d) (Kernel.create n y hs x kind w v d) :=
  (((h.setRoot (kind.root x) (some (.owned v))).object x { kind, handles := 1 } w).quiet y
    (quiet_two rfl rfl) (quiet_two rfl rfl)).write z _

theorem share {d : Place} (z : Admits Z hs d) (x : ObjId) :
    Both Z K G L S (Kernel.share m y hs x d) (Kernel.share n y hs x d) := by
  simp only [Kernel.share, h.objects]
  split
  · split
    · exact ((h.setObj _ _).quiet y (quiet_one rfl) (quiet_one rfl)).write z _
    · exact .error _ _
  · exact .error _ _

theorem begin (x : ObjId) : Both Z K G L S (beginStatement m y x) (beginStatement n y x) := by
  simp only [beginStatement, h.objects]
  split
  · split
    · exact .ok ((h.setObj _ _).quiet y (quiet_one rfl) (quiet_one rfl))
    · exact .error _ _
  · exact .error _ _

theorem beginAll (xs : List ObjId) : Both Z K G L S (beginStatements m y xs) (beginStatements n y xs) := by
  induction xs generalizing m n with
  | nil => exact .ok h
  | cons x xs ih =>
    simp only [beginStatements]
    rcases (h.begin (y := y) x).out with ⟨_, er⟩ | ⟨_, _, he, hl, hr⟩
    · simp only [er]
      exact .error _ _
    · simp only [hl, hr]
      exact ih he

theorem endOne {y' : StrandId} (x : ObjId) (r : Option Place) :
    Work Z K G L S (endHandle m y x r) (endHandle n y' x r) := by
  simp only [endHandle, h.objects]
  split
  · exact .error _ _
  · split
    · exact .error _ _
    · split <;> exact .ok ((h.setObj _ _).quietBoth y y' (quiet_one rfl) (quiet_one rfl)) _

/-- Two strands that end the same handles leave the machines alike and owe the
same ends of life. -/
theorem endMany {y' : StrandId} (xs : List ObjId) :
    Work Z K G L S (endHandles m y xs) (endHandles n y' xs) := by
  induction xs generalizing m n with
  | nil => exact .ok h []
  | cons x xs ih =>
    simp only [endHandles]
    rcases (h.endOne (y := y) (y' := y') x none).out with ⟨_, er⟩ | ⟨_, _, _, he, hl, hr⟩
    · simp only [er]
      exact .error _ _
    · simp only [hl, hr]
      rcases (ih he).out with ⟨_, er⟩ | ⟨_, _, _, hg, hl, hr⟩
      · simp only [er]
        exact .error _ _
      · simp only [hl, hr]
        exact .ok hg _

theorem complete (xs : List ObjId) : Work Z K G L S (completeStatement m y xs) (completeStatement n y xs) := by
  induction xs generalizing m n with
  | nil => exact .ok h []
  | cons x xs ih =>
    simp only [completeStatement]
    rcases ((h.quiet y (quiet_one (k := .atomicEnd x) rfl) (quiet_one (k := .atomicEnd x) rfl)).endOne
      (y := y) (y' := y) x none).out with ⟨_, er⟩ | ⟨_, _, _, he, hl, hr⟩
    · simp only [er]
      exact .error _ _
    · simp only [hl, hr]
      rcases (ih he).out with ⟨_, er⟩ | ⟨_, _, _, hg, hl, hr⟩
      · simp only [er]
        exact .error _ _
      · simp only [hl, hr]
        exact .ok hg _

theorem release {p : Place} (z : Z p.root) (w : Owned → List ObjId) :
    Work Z K G L S (Kernel.release w m y p) (Kernel.release w n y p) := by
  simp only [Kernel.release, h.get z]
  cases look : n.store.get? p with
  | none => exact .error _ _
  | some v =>
    cases put : n.store.put p none with
    | none => exact .error _ _
    | some t =>
      obtain ⟨s, below, like⟩ := h.put z put
      simp only [below]
      have after := like.quiet y (quiet_one (k := .access { kind := .consume, place := p }) rfl)
        (quiet_one (k := .access { kind := .consume, place := p }) rfl)
      cases v with
      | ref _ _ => exact .ok after []
      | range _ _ _ => exact .ok after []
      | owned v =>
        dsimp only
        split
        · exact after.endMany _
        · exact (after.quiet y (quiet_one rfl) (quiet_one rfl)).endMany _

/-- An end of life reads the object's root only for a receiver. -/
theorem life {y' : StrandId} {x : ObjId} {r : Option Place}
    (z : r.isSome = true → ∀ ob, n.obj? x = some ob → Z (ob.kind.root x)) (z' : ∀ p, r = some p → Z p.root) :
    Work Z K G L S (endOfLife m y x r) (endOfLife n y' x r) := by
  simp only [endOfLife, h.objects]
  cases found : n.obj? x with
  | none => exact .error _ _
  | some ob =>
    have he := (h.setObj x { ob with live := false }).quietBoth y y' (quiet_one (k := .endOfLife x r.isSome) rfl)
      (quiet_one (k := .endOfLife x r.isSome) rfl)
    dsimp only
    generalize (m.setObj x { ob with live := false }).emit y [.endOfLife x r.isSome] = m₁ at he ⊢
    generalize (n.setObj x { ob with live := false }).emit y' [.endOfLife x r.isSome] = n₁ at he ⊢
    split
    · exact .error _ _
    · cases r with
      | none =>
        dsimp only
        rw [he.walks x]
        split
        · exact .ok he _
        · exact .error _ _
      | some p =>
        dsimp only
        have at_ := z' p rfl
        rw [(he.reads at_).exist.symm, he.get (p := ⟨ob.kind.root x, []⟩) (z rfl ob found)]
        split
        · exact .error _ _
        · split
          · exact .error _ _
          · rename_i state _
            cases put : (n₁.store.setRoot (ob.kind.root x) none).put p (some state.received) with
            | none => exact .error _ _
            | some t =>
              obtain ⟨s, below, like⟩ := (he.setRoot (ob.kind.root x) none).put at_ put
              have below' : (m₁.store.setRoot (ob.kind.root x) none).put p (some state.received) = some s := below
              simp only [below']
              exact .ok (like.quietBoth y y' (quiet_two rfl rfl) (quiet_two rfl rfl)) _

theorem close {p d : Place}
    (z : ({ kind := .consume, place := p } : Access).admitted hs = true → Z p.root) :
    Work Z K G L S (Kernel.close m y hs p d) (Kernel.close n y hs p d) := by
  cases ok : Kernel.close n y hs p d with
  | error e => exact .error _ _
  | ok res =>
    simp only [Kernel.close] at ok ⊢
    split at ok
    · rename_i x t defined admitted look put
      have at_ : Z p.root := z (Bool.and_eq_true_iff.mp defined).2
      obtain ⟨s, below, like⟩ := h.put at_ put
      have defined' := (h.reads at_).defined (acc := { kind := .consume, place := p }) defined
      rw [defined', admitted, h.get at_, look, below, ← ok]
      exact (like.quiet y (quiet_two rfl rfl) (quiet_two rfl rfl)).endOne _ _
    · cases ok
    · cases ok

/-! ## Starting and joining members -/

omit h in
theorem start {site : Nat} {cells : List Cell} {r : StrandReach} (other : o.length ≠ L) :
    ∀ (ms : List (P × List (String × Held))) (i : Nat) {m n : Machine P}, Like Z K G L S m n →
      (∀ j, (n.counts o).started ≤ j → G (o ++ [j]) = false) →
      Like Z K G L S (startMembers m y o site cells r i ms).1 (startMembers n y o site cells r i ms).1 ∧
        (startMembers m y o site cells r i ms).2 = (startMembers n y o site cells r i ms).2
  | [], _, _, _, h, _ => ⟨h, rfl⟩
  | (entry, args) :: ms, i, m, n, h, fresh => by
    simp only [startMembers, h.counts]
    let numbered := (List.range cells.length).zip cells
    let member : Strand P :=
      { id := o ++ [(n.counts o).started],
        frames := [{ point := entry, act := (o ++ [(n.counts o).started], 0),
                     origin := o ++ [(n.counts o).started] }],
        member := true, starter := y,
        redirect := (numbered.map fun (i, cl) => (cl.places, copyPlace (o ++ [(n.counts o).started], 0) i)) ++
          r.redirect,
        within := r.holding, withinReadOnly := r.readOnly }
    have free : G member.id = false := fresh _ (Nat.le_refl _)
    have next := ((((h.bind (o ++ [(n.counts o).started], 0) (args ++ numbered.filterMap fun (i, cl) =>
      cl.initialCopy.map fun h => (copyName i, h))).push member free).key (o ++ [(n.counts o).started])
      { origin := o, site, index := i, taken := true } fun _ => other).setCounts o
        { n.counts o with started := (n.counts o).started + 1 }).quiet y
      (quiet_start (o ++ [(n.counts o).started]) (o ++ [(n.counts o).started], 0) args)
      (quiet_start (o ++ [(n.counts o).started]) (o ++ [(n.counts o).started], 0) args)
    have rest := start (site := site) (cells := cells) (r := r) other ms (i + 1) next (by
      intro j le
      rw [StepWalk.counts_emit, StepWalk.counts_setCounts] at le
      exact fresh j (Nat.le_of_succ_le le))
    exact ⟨rest.1, congrArg _ rest.2⟩

omit h in
theorem inOrder {site : Nat} :
    ∀ (ms : List (P × List (String × Held))) (i : Nat) {m n : Machine P}, Like Z K G L S m n →
      Like Z K G L S (inOrderMembers m o site i ms).1 (inOrderMembers n o site i ms).1 ∧
        (inOrderMembers m o site i ms).2 = (inOrderMembers n o site i ms).2
  | [], _, _, _, h => ⟨h, rfl⟩
  | (entry, args) :: ms, i, m, n, h => by
    simp only [inOrderMembers, h.counts]
    have rest := inOrder (site := site) ms (i + 1) (((h.bind (o ++ [(n.counts o).started], 0) args).key
      (o ++ [(n.counts o).started]) { origin := o, site, index := i, taken := false }
        fun t => by cases t).setCounts o { n.counts o with started := (n.counts o).started + 1 })
    exact ⟨rest.1, congrArg _ rest.2⟩

omit h in
private theorem refused {p : Place} {v : Held} (no : ({ kind := .write, place := p } : Access).admitted hs ≠ true) :
    ∃ e, lifecycleWrite n y hs p v = .error e := by
  simp only [lifecycleWrite]
  split
  · rename_i defined _
    exact absurd (Bool.and_eq_true_iff.mp defined).2 no
  · exact ⟨_, rfl⟩

theorem reduce {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (target : Admits Z r.writeHolding (cl.cell.redirectBy r.redirect))
    (copies : ∀ a ∈ acts, Z (.binding a (copyName cl.index))) :
    Both Z K G L S (reduceCell m y r acts cl) (reduceCell n y r acts cl) := by
  obtain ⟨i, below, p, family⟩ := cl
  have copy : ∀ a ∈ acts, m.store.get? ⟨.binding a (copyName i), below⟩ = n.store.get? ⟨.binding a (copyName i), below⟩ :=
    fun a ha => h.get (p := ⟨.binding a (copyName i), below⟩) (copies a ha)
  have reads := SerialJoins.quiet_reads acts ⟨i, below, p, family⟩
  cases family with
  | op e op =>
    by_cases adm : ({ kind := .write, place := p.redirectBy r.redirect } : Access).admitted r.writeHolding = true
    · have values : (acts.filterMap fun a => match m.store.get? ⟨.binding a (copyName i), below⟩ with
          | some (.owned w) => some w
          | _ => none) = acts.filterMap fun a => match n.store.get? ⟨.binding a (copyName i), below⟩ with
          | some (.owned w) => some w
          | _ => none :=
        WinFacts.filterMap_congr_mem _ fun a ha => by rw [copy a ha]
      have all : ∀ k ∈ EvKind.access { kind := .read, place := p.redirectBy r.redirect } ::
          acts.map (fun a => EvKind.access { kind := .read, place := ⟨.binding a (copyName i), below⟩ }), hostKind k = false := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · rfl
        · exact reads k hk
      simp only [reduceCell, h.get (target adm)]
      erw [values]
      split
      · split
        · rename_i few
          split
          · exact .error _ _
          · rename_i many
            exact absurd few many
        · rename_i few
          split
          · rename_i many
            exact absurd many few
          · exact (h.quiet y all all).write target _
      · exact .error _ _
    · have bad : ∃ w, reduceCell n y r acts ⟨i, below, p, .op e op⟩ = .error w := by
        simp only [reduceCell]
        split
        · split
          · exact ⟨_, rfl⟩
          · exact refused adm
        · exact ⟨_, rfl⟩
      obtain ⟨_, eq⟩ := bad
      rw [eq]
      exact .error _ _
  | mark x =>
    simp only [reduceCell]
    rw [show (acts.any fun a => (m.store.get? ((CellPart.mk i below p (.mark x)).copy a)).isSome) =
      acts.any fun a => (n.store.get? ((CellPart.mk i below p (.mark x)).copy a)).isSome from
        SerialJoins.any_like acts fun a ha => congrArg Option.isSome (copy a ha)]
    split
    · exact (h.quiet y reads reads).write target _
    · exact .ok (h.quiet y reads reads)

theorem reduceEach {r : StrandReach} {acts : List ActId} {cells : List CellPart}
    (targets : ∀ cl ∈ cells, Admits Z r.writeHolding (cl.cell.redirectBy r.redirect))
    (copies : ∀ a ∈ acts, ∀ name, Z (.binding a name)) :
    Both Z K G L S (reduceParts m y r acts cells) (reduceParts n y r acts cells) := by
  induction cells generalizing m n with
  | nil => exact .ok h
  | cons cl cells ih =>
    simp only [reduceParts]
    rcases (h.reduce (y := y) (targets _ List.mem_cons_self) fun a ha => copies a ha _).out with
      ⟨_, er⟩ | ⟨_, _, he, hl, hr⟩
    · simp only [er]
      exact .error _ _
    · simp only [hl, hr]
      exact ih he fun c hc => targets c (List.mem_cons_of_mem _ hc)

theorem reduces {r : StrandReach} {acts : List ActId} {cells : List Cell}
    (targets : ∀ x ∈ joinedParts n.store acts 0 cells, Admits Z r.writeHolding (x.cell.redirectBy r.redirect))
    (copies : ∀ a ∈ acts, ∀ name, Z (.binding a name)) :
    Both Z K G L S (reduceCells m y r acts 0 cells) (reduceCells n y r acts 0 cells) := by
  have reads := SerialJoins.quiet_family acts 0 cells
  unfold reduceCells
  rw [joinedParts_congr (fun a ha j => h.get (p := copyPlace a j) (copies a ha _)) cells 0]
  exact (h.quiet y reads reads).reduceEach targets copies

theorem results {r : StrandReach} {ids : List StrandId} (known : ∀ i ∈ ids, K i)
    (dests : ∀ i ∈ ids, ∀ x d, n.strand? i = some x → x.resultTo = some d →
      Admits Z r.writeHolding (d.redirectBy r.redirect)) :
    Both Z K G L S (joinResults m y r ids) (joinResults n y r ids) := by
  induction ids generalizing m n with
  | nil => exact .ok h
  | cons i ids ih =>
    have rest : ∀ {m n : Machine P}, Like Z K G L S m n → (∀ i ∈ ids, ∀ x d, n.strand? i = some x →
        x.resultTo = some d → Admits Z r.writeHolding (d.redirectBy r.redirect)) →
        Both Z K G L S (joinResults m y r ids) (joinResults n y r ids) :=
      fun g ds => ih g (fun i hi => known i (List.mem_cons_of_mem _ hi)) ds
    have later := fun j (hj : j ∈ ids) => dests j (List.mem_cons_of_mem _ hj)
    have same := h.strands i (known i List.mem_cons_self)
    simp only [joinResults]
    cases hn : n.strand? i with
    | none =>
      have hm : m.strand? i = none := by
        cases hm : m.strand? i with
        | none => rfl
        | some _ => simp [hm, hn] at same
      simp only [hm]
      exact rest h later
    | some b =>
      obtain ⟨a, hm, eq⟩ : ∃ a, m.strand? i = some a ∧ a.bare = b.bare := by
        cases hm : m.strand? i with
        | none => simp [hm, hn] at same
        | some a =>
          rw [hm, hn] at same
          exact ⟨a, rfl, Option.some.inj same⟩
      have to : a.resultTo = b.resultTo := (congrArg Strand.resultTo eq :)
      have res : a.result = b.result := (congrArg Strand.result eq :)
      simp only [hm, to, res]
      cases dest : b.resultTo with
      | none => exact rest h later
      | some d =>
        cases result : b.result with
        | none => exact .error _ _
        | some v =>
          dsimp only
          rcases (h.write (y := y) (dests i List.mem_cons_self b d hn dest) v).out with
            ⟨_, er⟩ | ⟨_, n', he, hl, hr⟩
          · simp only [er]
            exact .error _ _
          · simp only [hl, hr]
            refine rest he fun j hj x d' look => later j hj x d' ?_
            unfold Machine.strand? at look ⊢
            rw [lifecycleWrite_strands hr] at look
            exact look

theorem produce {call : Nat} {v : Held} {ws : List (Place × Held)} (k : K y) (z : ∀ x ∈ ws, Admits Z hs x.1) :
    Both Z K G L S (Kernel.produce m y hs call v ws) (Kernel.produce n y hs call v ws) := by
  simp only [Kernel.produce]
  rcases ((h.emit k [.hostProduce call v (ws.map Prod.snd)]).writes (y := y) z).out with
    ⟨_, er⟩ | ⟨_, _, he, hl, hr⟩
  · rw [er]
    exact .error _ _
  · rw [hl, hr]
    exact .ok (he.mark _ _)

end Like

end Kernel.SerialLike
