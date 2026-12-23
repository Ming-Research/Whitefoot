import Whitefoot.ConcurrencyProof.FrameSample
import Whitefoot.Reachability

/-!
# Block F3 of part L12's proofs (#826)

Proves the part of the frame statement of reads for the class of sites
(`FrameRepeatsSites`, `frameRepeatsSites`): an overlap site under either
choice, a start, a join, and the step of a strand that is joining. The frame
statements of writes and records are proved whole in `FrameStep.lean`, and
what a step's events decide in `FrameReads.lean`. Takes no statement as a
premise. It rests on the lemmas the three classes share (`FrameReads.lean`)
and on two steps built side by side (`FrameSample.lean`), which also proves
the start (`repeats_start`)
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7).

- The step of a joining strand reads the records of the strands it joins,
  their copies of the site's cells and which bindings of their first
  activations have left scope; each of its operations is taken alike by two
  machines that agree there (`Quiet`), and a place it accesses is one its
  events name (`Named`).
- The members of a site are numbered by the counts of the site's origin, on
  which the two machines agree, and no strand or activation has a member's
  identity before (`Fresh`).
- `repeats_control` gives the conclusion for a row's control from what the
  control does to the two machines after the row.
-/

namespace Kernel
namespace FrameSites

open FrameStep FrameReads FrameSample StorePut

variable {C P : Type} {m n m' n' a b : Machine P} {s y o : StrandId}
  {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop}

/-! ## Places the events name -/

theorem named_mono {q : Place} (pre : a.trace.toList <+: m.trace.toList)
    (grow : m.trace.toList <+: m'.trace.toList) (h : Named a m q) : Named a m' q := by
  obtain ⟨l, e⟩ := grow
  obtain ⟨ev, hv, rest⟩ := h
  exact ⟨ev, by rw [stepEvents_extend pre e.symm]; exact List.mem_append_left _ hv, rest⟩

theorem write_grows {hs : List ObjId} {p : Place} {v : Held} (hr : m.record = true)
    (ok : lifecycleWrite m y hs p v = .ok m') : m'.record = true ∧ m.trace.toList <+: m'.trace.toList := by
  obtain ⟨_, _, w, _⟩ := (Pair.self hr (fun _ => True) []).write (y := y) trivial trivial ok
  exact ⟨w.agree.recordL, w.preL⟩

/-! ## Operations that create no object and start no strand -/

/-- Two steps built side by side from `a` and `b` whose events so far create
no object and start no strand, and which add no member. -/
structure Quiet (Z : Place → Prop) (A : ActId → Prop) (T : StrandId → Prop) (o : StrandId)
    (a b m n : Machine P) : Prop where
  pair : Pair Z A T o a b ((stepEvents a m).map (·.kind)) m n
  plain : ∀ k ∈ (stepEvents a m).map (·.kind), Plain k
  membersL : m.members = a.members
  membersR : n.members = b.members

theorem Quiet.of {ks : List EvKind} (h : Pair Z A T o a b ks m n) (plain : ∀ k ∈ ks, Plain k)
    (ml : m.members = a.members) (mr : n.members = b.members) : Quiet Z A T o a b m n :=
  ⟨by rw [h.kinds]; exact h, by rw [h.kinds]; exact plain, ml, mr⟩

/-- A machine beside itself, compared everywhere. -/
theorem Quiet.self (hr : m.record = true) :
    Quiet (fun _ => True) (fun _ => True) (fun _ => True) ([] : StrandId) m m m m :=
  .of (Pair.self hr _ _) (fun _ h => by cases h) rfl rfl

theorem Quiet.emit (h : Quiet Z A T o a b m n) (hy : T y) (new : List EvKind) (plain : ∀ k ∈ new, Plain k) :
    Quiet Z A T o a b (m.emit y new) (n.emit y new) :=
  .of (h.pair.emit hy new)
    (fun k hk => (List.mem_append.mp hk).elim (h.plain k) (plain k))
    ((emit_members _ _ _).trans h.membersL) ((emit_members _ _ _).trans h.membersR)

/-- A write to a place the step's events name. -/
theorem Quiet.write (h : Quiet Z A T o a b m n) (hy : T y) {hs : List ObjId} {p : Place} {v : Held}
    (hp : Z p) (ok : lifecycleWrite m y hs p v = .ok m') :
    ∃ n', lifecycleWrite n y hs p v = .ok n' ∧ Quiet Z A T o a b m' n' := by
  obtain ⟨n', right, w, _, ml, mr⟩ := h.pair.write hy hp ok
  exact ⟨n', right, .of w
    (fun k hk => (List.mem_append.mp hk).elim (h.plain k) fun hk => row_plain hk)
    (ml.trans h.membersL) (mr.trans h.membersR)⟩

/-- The place a write names is among those the step names. -/
theorem written_named (hr : m.record = true) (pre : a.trace.toList <+: m.trace.toList) {hs : List ObjId}
    {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok m') : Named a m' p := by
  obtain ⟨t, _, rfl, _⟩ := writeAlike (m := m) (n := m) ⟨⟨rfl, Iff.rfl⟩, rfl⟩ ok
  have e : stepEvents a (({ m with store := t } : Machine P).emit y (written p v)) =
      stepEvents a m ++ emitted ({ m with store := t } : Machine P) y (written p v) :=
    stepEvents_emit (m := ({ m with store := t } : Machine P)) pre hr y _
  obtain ⟨ev, hv, k⟩ := List.mem_map.mp (by
    rw [emitted_kinds]
    exact access_mem_ofWrite { kind := .write, place := p } p v :
      EvKind.access { kind := .write, place := p } ∈
        (emitted ({ m with store := t } : Machine P) y (written p v)).map (·.kind))
  exact ⟨ev, by rw [e]; exact List.mem_append_right _ hv, _, k, rfl⟩

/-! ## The reductions of a join -/

/-- The values the members' copies of cell number `i` hold. -/
def copied (m : Machine P) (acts : List ActId) (i : Nat) : List Owned :=
  acts.filterMap fun a =>
    match m.store.get? (copyPlace a i) with
    | some (.owned w) => some w
    | _ => none

/-- Whether some member's copy of cell number `i` holds a value. -/
def marked (m : Machine P) (acts : List ActId) (i : Nat) : Bool :=
  acts.any fun a => (m.store.get? (copyPlace a i)).isSome

/-- The reads of the members' copies of cell number `i`. -/
def copyReads (acts : List ActId) (i : Nat) : List EvKind :=
  acts.map fun a => EvKind.access { kind := .read, place := copyPlace a i }

theorem copyReads_plain (acts : List ActId) (i : Nat) : ∀ k ∈ copyReads acts i, Plain k := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem copies_alike (h : Agree Z A T o m n) {acts : List ActId} (ha : ∀ act ∈ acts, A act) (i : Nat) :
    copied m acts i = copied n acts i ∧ marked m acts i = marked n acts i := by
  have same : ∀ act ∈ acts, m.store.get? (copyPlace act i) = n.store.get? (copyPlace act i) :=
    fun act mem => ((h.acts act (ha act mem)).reads (copyName i) []).get
  clear ha
  induction acts with
  | nil => exact ⟨rfl, rfl⟩
  | cons act acts ih =>
    obtain ⟨c, k⟩ := ih fun x hx => same x (List.mem_cons_of_mem _ hx)
    have first := same act List.mem_cons_self
    unfold copied at c ⊢
    unfold marked at k ⊢
    constructor
    · rw [List.filterMap_cons, List.filterMap_cons, first, c]
    · rw [List.any_cons, List.any_cons, first, k]

section Cell

variable {r : StrandReach} {acts : List ActId} {i : Nat} {cl : Cell}

theorem op_shape {identity : Owned} {combine : Owned → Owned → Owned} (fam : cl.family = .op identity combine)
    (ok : reduceCell m y r acts i cl = .ok m') :
    ∃ v, m.store.get? (cl.cell.redirectBy r.redirect) = some (.owned v) ∧
      (copied m acts i).length = acts.length ∧
      lifecycleWrite (m.emit y (.access { kind := .read, place := cl.cell.redirectBy r.redirect } :: copyReads acts i))
        y r.writeHolding (cl.cell.redirectBy r.redirect) (.owned ((copied m acts i).foldl combine v)) = .ok m' := by
  simp only [reduceCell, fam] at ok
  split at ok
  · rename_i v g
    split at ok
    · cases ok
    · rename_i full
      exact ⟨v, g, Decidable.byContradiction fun ne => full (bne_iff_ne.mpr ne), ok⟩
  · cases ok

theorem op_takes {identity : Owned} {combine : Owned → Owned → Owned} (fam : cl.family = .op identity combine)
    {v : Owned} (g : m.store.get? (cl.cell.redirectBy r.redirect) = some (.owned v))
    (full : (copied m acts i).length = acts.length) :
    reduceCell m y r acts i cl =
      lifecycleWrite (m.emit y (.access { kind := .read, place := cl.cell.redirectBy r.redirect } :: copyReads acts i))
        y r.writeHolding (cl.cell.redirectBy r.redirect) (.owned ((copied m acts i).foldl combine v)) := by
  simp only [reduceCell, fam, g]
  exact ite_eq_right fun ne => bne_iff_ne.mp ne full

theorem mark_shape {constant : Owned} (fam : cl.family = .mark constant) :
    reduceCell m y r acts i cl =
      if marked m acts i = true then
        lifecycleWrite (m.emit y (copyReads acts i)) y r.writeHolding (cl.cell.redirectBy r.redirect)
          (.owned constant)
      else .ok (m.emit y (copyReads acts i)) := by
  simp only [reduceCell, fam]
  rfl

theorem Quiet.cell (h : Quiet Z A T o a b m n) (hy : T y) (ha : ∀ act ∈ acts, A act)
    (ok : reduceCell m y r acts i cl = .ok m') (hz : ∀ q, Named a m' q → Z q) :
    ∃ n', reduceCell n y r acts i cl = .ok n' ∧ Quiet Z A T o a b m' n' := by
  obtain ⟨sameCopies, sameMarks⟩ := copies_alike h.pair.agree ha i
  cases fam : cl.family with
  | op identity combine =>
    obtain ⟨v, g, full, left⟩ := op_shape fam ok
    have q := h.emit hy (.access { kind := .read, place := cl.cell.redirectBy r.redirect } :: copyReads acts i)
      fun k hk => by
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
        · exact copyReads_plain _ _ k hk
    have target := hz _ (written_named q.pair.agree.recordL q.pair.preL left)
    obtain ⟨n', right, q'⟩ := q.write hy target left
    refine ⟨n', ?_, q'⟩
    rw [op_takes fam ((h.pair.agree.places _ target).get.symm.trans g) (by rw [← sameCopies]; exact full),
      ← sameCopies]
    exact right
  | mark constant =>
    rw [mark_shape fam] at ok
    have q := h.emit hy (copyReads acts i) (copyReads_plain _ _)
    by_cases some_ : marked m acts i = true
    · rw [ite_eq_left some_] at ok
      obtain ⟨n', right, q'⟩ := q.write hy (hz _ (written_named q.pair.agree.recordL q.pair.preL ok)) ok
      refine ⟨n', ?_, q'⟩
      rw [mark_shape fam, ite_eq_left (by rw [← sameMarks]; exact some_)]
      exact right
    · rw [ite_eq_right some_] at ok
      cases ok
      refine ⟨_, ?_, q⟩
      rw [mark_shape fam, ite_eq_right (by rw [← sameMarks]; exact some_)]

end Cell

/-- The reductions into every cell of a join. -/
theorem cellsAlike {r : StrandReach} {acts : List ActId} : ∀ (cells : List Cell) {Z : Place → Prop}
    {A : ActId → Prop} {T : StrandId → Prop} {o y : StrandId} {a b m n m' : Machine P} {i : Nat},
    Quiet Z A T o a b m n → T y → (∀ act ∈ acts, A act) → reduceCells m y r acts i cells = .ok m' →
    (∀ q, Named a m' q → Z q) → ∃ n', reduceCells n y r acts i cells = .ok n' ∧ Quiet Z A T o a b m' n'
  | [], _, _, _, _, _, _, _, _, n, _, _, h, _, _, ok, _ => by
    rw [reduceCells] at ok
    cases ok
    exact ⟨n, by rw [reduceCells], h⟩
  | cl :: cells, _, _, _, _, y, a, _, m, _, m', _, h, hy, ha, ok, hz => by
    rw [reduceCells] at ok
    split at ok <;> try contradiction
    rename_i m₁ first
    obtain ⟨_, _, one⟩ := (Quiet.self h.pair.agree.recordL).cell (y := y) trivial (fun _ _ => trivial) first
      fun _ _ => trivial
    obtain ⟨_, _, more⟩ := cellsAlike cells (Quiet.self one.pair.agree.recordL) (y := y) trivial
      (fun _ _ => trivial) ok fun _ _ => trivial
    obtain ⟨n₁, right, h₁⟩ := h.cell hy ha first fun q hq =>
      hz q (named_mono (h.pair.preL.trans one.pair.preL) more.pair.preL hq)
    obtain ⟨n', rest, h'⟩ := cellsAlike cells h₁ hy ha ok hz
    exact ⟨n', by rw [reduceCells, right]; exact rest, h'⟩

/-! ## The results of a join -/

theorem resultsAlike {r : StrandReach} : ∀ (ids : List StrandId) {Z : Place → Prop}
    {A : ActId → Prop} {T : StrandId → Prop} {o y : StrandId} {a b m n m' : Machine P},
    Quiet Z A T o a b m n → T y → (∀ t ∈ ids, T t) → joinResults m y r ids = .ok m' →
    (∀ q, Named a m' q → Z q) → ∃ n', joinResults n y r ids = .ok n' ∧ Quiet Z A T o a b m' n'
  | [], _, _, _, _, _, _, _, _, n, _, h, _, _, ok, _ => by
    rw [joinResults] at ok
    cases ok
    exact ⟨n, by rw [joinResults], h⟩
  | t :: ids, _, _, _, _, y, a, _, m, n, m', h, hy, ht, ok, hz => by
    have same := h.pair.agree.strands t (ht t List.mem_cons_self)
    have rest := fun x hx => ht x (List.mem_cons_of_mem _ hx)
    cases hx : m.strand? t with
    | none =>
      simp only [joinResults, hx] at ok
      obtain ⟨n', right, h'⟩ := resultsAlike ids h hy rest ok hz
      exact ⟨n', by simp only [joinResults, ← same, hx]; exact right, h'⟩
    | some x =>
      cases hd : x.resultTo with
      | none =>
        simp only [joinResults, hx, hd] at ok
        obtain ⟨n', right, h'⟩ := resultsAlike ids h hy rest ok hz
        exact ⟨n', by simp only [joinResults, ← same, hx, hd]; exact right, h'⟩
      | some d =>
        cases hv : x.result with
        | none => simp [joinResults, hx, hd, hv] at ok
        | some v =>
          simp only [joinResults, hx, hd, hv] at ok
          split at ok <;> try contradiction
          rename_i m₁ first
          have one := write_grows h.pair.agree.recordL first
          obtain ⟨_, _, more⟩ := resultsAlike ids (Quiet.self one.1) (y := y) trivial (fun _ _ => trivial) ok
            fun _ _ => trivial
          obtain ⟨n₁, right, h₁⟩ := h.write hy (hz _ (named_mono (h.pair.preL.trans one.2) more.pair.preL
            (written_named h.pair.agree.recordL h.pair.preL first))) first
          obtain ⟨n', last, h'⟩ := resultsAlike ids h₁ hy rest ok hz
          exact ⟨n', by simp only [joinResults, ← same, hx, hd, hv, right]; exact last, h'⟩

/-! ## No write lists a root twice -/

theorem clean_write {hs : List ObjId} {p : Place} {v : Held} (h : (m.store.roots.map (·.1)).Nodup)
    (ok : lifecycleWrite m y hs p v = .ok m') : (m'.store.roots.map (·.1)).Nodup := by
  simp only [lifecycleWrite] at ok
  split at ok <;> try contradiction
  rename_i t _ put
  cases ok
  rw [emit_store]
  obtain ⟨_, rfl, _⟩ := put_root put
  exact HandleCount.unique_set h _ _

theorem clean_cell {r : StrandReach} {acts : List ActId} {i : Nat} {cl : Cell}
    (h : (m.store.roots.map (·.1)).Nodup) (ok : reduceCell m y r acts i cl = .ok m') :
    (m'.store.roots.map (·.1)).Nodup := by
  cases fam : cl.family with
  | op identity combine =>
    obtain ⟨_, _, _, left⟩ := op_shape fam ok
    exact clean_write (by rw [emit_store]; exact h) left
  | mark constant =>
    rw [mark_shape fam] at ok
    split at ok
    · exact clean_write (by rw [emit_store]; exact h) ok
    · cases ok
      rw [emit_store]
      exact h

theorem clean_cells {r : StrandReach} {acts : List ActId} : ∀ (cells : List Cell) {m m' : Machine P} {i : Nat},
    (m.store.roots.map (·.1)).Nodup → reduceCells m y r acts i cells = .ok m' →
    (m'.store.roots.map (·.1)).Nodup
  | [], _, _, _, h, ok => by
    rw [reduceCells] at ok
    cases ok
    exact h
  | cl :: cells, _, _, _, h, ok => by
    rw [reduceCells] at ok
    split at ok <;> try contradiction
    rename_i first
    exact clean_cells cells (clean_cell h first) ok

theorem clean_results {r : StrandReach} : ∀ (ids : List StrandId) {m m' : Machine P},
    (m.store.roots.map (·.1)).Nodup → joinResults m y r ids = .ok m' → (m'.store.roots.map (·.1)).Nodup
  | [], _, _, h, ok => by
    rw [joinResults] at ok
    cases ok
    exact h
  | _ :: ids, _, _, h, ok => by
    rw [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact clean_results ids h ok
      | (rename_i _ hw; exact clean_results ids (clean_write h hw) ok)

/-! ## The ends of the joined strands' first activations -/

theorem Quiet.ends (h : Quiet Z A T o a b m n) (hy : T y) {acts : List ActId} (ha : ∀ act ∈ acts, A act)
    (um : (m.store.roots.map (·.1)).Nodup) (un : (n.store.roots.map (·.1)).Nodup) :
    Quiet Z A T o a b ((m.emit y (acts.flatMap (activationEnd m))).dropActivations acts)
      ((n.emit y (acts.flatMap (activationEnd n))).dropActivations acts) := by
  have same := activationEnds_alike um un fun act mem => h.pair.agree.acts act (ha act mem)
  have p : Pair Z A T o a b ((stepEvents a m).map (·.kind) ++ acts.flatMap (activationEnd m))
      (m.emit y (acts.flatMap (activationEnd m))) (n.emit y (acts.flatMap (activationEnd n))) :=
    ⟨h.pair.agree.emit y same, h.pair.preL.trans (emit_grows h.pair.agree.recordL y _),
      h.pair.preR.trans (emit_grows h.pair.agree.recordR y _),
      stepEvents_alike h.pair.preL h.pair.preR h.pair.agree.recordL h.pair.agree.recordR h.pair.events same
        (h.pair.agree.origin hy),
      by rw [stepEvents_emit h.pair.preL h.pair.agree.recordL, List.map_append, emitted_kinds]⟩
  refine .of (p.silent (p.agree.drops acts) rfl rfl) (fun k hk => ?_)
    ((emit_members m y _).trans h.membersL) ((emit_members n y _).trans h.membersR)
  rcases List.mem_append.mp hk with hk | hk
  · exact h.plain k hk
  · obtain ⟨_, _, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨_, rfl⟩ := activationEnd_scope hk
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

/-! ## The whole conclusion of a step -/

/-- Fewer strands compared, or as many whose records are the same. -/
theorem pair_strands {T' : StrandId → Prop} {ks : List EvKind} (h : Pair Z A T o a b ks m n)
    (same : ∀ t, T' t → m.strand? t = n.strand? t) : Pair Z A T' o a b ks m n :=
  ⟨{ h.agree with strands := same }, h.preL, h.preR, h.events, h.kinds⟩

/-- The whole conclusion of the frame of reads, from two steps built side by
side that create no object, add the same members and leave each strand they
start with one record. -/
theorem repeats_of [Code C P] {c : C} {env : Env} {ks : List EvKind} {m₁ n₁ : Machine P} {e : List Effect}
    {added : List (StrandId × MemberKey)}
    (h : Pair (Named m (commit m₁ e)) (· ∈ m.stepActs (commit m₁ e) s) T o m n ks m₁ n₁)
    (hs : T s) (ho : m.originOf s = o) (step : stepAt c env.unordered n (.strand s) = some (commit n₁ e))
    (ml : m₁.members = m.members ++ added) (mr : n₁.members = n.members ++ added)
    (made : ∀ x, EvKind.create x ∉ ks) (begun : ∀ t, EvKind.start t ∈ ks → T t) :
    Repeats c env m (commit m₁ e) n (.strand s) := by
  have kind : ∀ ev ∈ stepEvents m (commit m₁ e), ev.kind ∈ ks := fun ev hv => by
    rw [← h.kinds]
    exact List.mem_map.mpr ⟨ev, hv, rfl⟩
  refine ⟨commit n₁ e, step, h.events.symm, (h.agree.strands s hs).symm, ?_, h.agree.ended.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show m.originOf (StepSource.concerns (.strand s)) = o from ho]
    exact h.agree.counts.symm
  · rintro ⟨root, path⟩ ⟨ev, hv, x, k, _, cov⟩
    obtain ⟨same, d, more⟩ := ov_covers_iff.mp cov
    dsimp only at same more
    rw [same, ← more]
    exact below_of (h.agree.places x.place ⟨ev, hv, x, k, rfl⟩).get.symm d
  · intro act ha
    have g := h.agree.acts act ha
    exact ⟨g.live.symm, fun name => ⟨(g.roots name).symm, (g.ended name).symm⟩⟩
  · intro ev hv x k
    exact absurd (by rw [← k]; exact kind ev hv) (made x)
  · intro z
    constructor
    · intro hz
      have hz : z ∈ m₁.members := hz
      rw [ml] at hz
      exact (List.mem_append.mp hz).imp id fun hz => by
        show z ∈ n₁.members
        rw [mr]
        exact List.mem_append_right _ hz
    · intro hz
      have hz : z ∈ n₁.members := hz
      rw [mr] at hz
      exact (List.mem_append.mp hz).imp id fun hz => by
        show z ∈ m₁.members
        rw [ml]
        exact List.mem_append_right _ hz
  · intro ev hv t k
    exact (h.agree.strands t (begun t (by rw [← k]; exact kind ev hv))).symm

/-! ## The step of a joining strand -/

theorem waiting_alike : ∀ {ids : List StrandId}, (∀ t ∈ ids, m.strand? t = n.strand? t) →
    waitingAtJoin m ids = waitingAtJoin n ids
  | [], _ => rfl
  | t :: ids, h => by
    have rest := waiting_alike fun x hx => h x (List.mem_cons_of_mem t hx)
    unfold waitingAtJoin at rest ⊢
    rw [List.find?_cons, List.find?_cons, h t List.mem_cons_self, rest]

section Joining

variable [Code C P] {c : C} {env : Env} {st : Strand P} {ids : List StrandId} {cells : List Cell} {next : P}
  {m₁ : Machine P} {e : List Effect}

/-- The step of a joining strand that owes nothing. -/
theorem joining_shape (going : m.ended = none) (hs : m.strand? st.id = some st) (active : st.completed = false)
    (owes : st.pending = []) (mode : st.mode = .joining ids cells next) :
    stepStrand c env.unordered m st.id = .next m₁ e ↔
      ∃ m₂ m₃, waitingAtJoin m ids = none ∧
        reduceCells (m.emit st.id (ids.map EvKind.join)) st.id st.reach (ids.map fun i => (i, 0)) 0 cells = .ok m₂ ∧
        joinResults m₂ st.id st.reach ids = .ok m₃ ∧
        m₁ = ((m₃.emit st.id ((ids.map fun i => (i, 0)).flatMap (activationEnd m₃))).dropActivations
          (ids.map fun i => (i, 0))).setStrand (Strand.goto { st with steps := st.steps + 1, mode := .run } next) ∧
        e = [] := by
  cases st
  dsimp only at hs active owes mode ⊢
  subst active owes mode
  unfold stepStrand
  simp only [going, hs, exhausted_unordered, Bool.false_eq_true, ↓reduceIte, Strand.reach]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i free
      split at h
      · rename_i m₂ red
        split at h
        · rename_i m₃ res
          cases h
          exact ⟨m₂, m₃, free, red, res, rfl, rfl⟩
        · cases h
      · cases h
  · rintro ⟨m₂, m₃, free, red, res, rfl, rfl⟩
    simp only [free, red, res]

/-- The step of a joining strand is taken alike. -/
theorem repeats_joining
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .joining ids cells next)
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  obtain ⟨m₁, e, hn, _, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  obtain ⟨m₂, m₃, free, red, res, rfl, rfl⟩ := (joining_shape going hs active owes mode).mp hn
  have joined : ∀ t ∈ ids, m.strand? t = n.strand? t := fun t ht =>
    (ag.joined st hs t (by rw [mode]; exact List.contains_iff_mem.mpr ht)).symm
  have joinPlain : ∀ k ∈ ids.map EvKind.join, Plain k := fun k hk => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
    exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
  have start : Quiet _ _ (fun t => t = st.id ∨ t ∈ ids) _ m n m n :=
    .of (pair_strands (Pair.start im inn ag) fun t ht => ht.elim (fun e => by rw [e]; exact ag.strand.symm) (joined t))
      (fun _ h => by cases h) rfl rfl
  have own : (fun t => t = st.id ∨ t ∈ ids) st.id := .inl rfl
  have firsts : ∀ (x : Machine P), ∀ act ∈ ids.map (fun i => ((i, 0) : ActId)), act ∈ m.stepActs x st.id := fun x act mem => by
    unfold Machine.stepActs
    refine List.mem_append_right _ ?_
    rw [hs]
    dsimp only
    rw [owes, mode]
    exact mem
  obtain ⟨_, _, one⟩ := cellsAlike cells ((Quiet.self im.record).emit (y := st.id) trivial _ joinPlain)
    (y := st.id) trivial (fun _ _ => trivial) red fun _ _ => trivial
  obtain ⟨_, _, two⟩ := resultsAlike ids (Quiet.self one.pair.agree.recordL) (y := st.id) trivial
    (fun _ _ => trivial) res fun _ _ => trivial
  have last := emit_grows two.pair.agree.recordL st.id
    ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₃))
  obtain ⟨n₂, redn, q⟩ := cellsAlike cells (start.emit own _ joinPlain) own (firsts _) red fun q hq =>
    named_mono one.pair.preL (two.pair.preL.trans last) hq
  obtain ⟨n₃, resn, q⟩ := resultsAlike ids q own (fun _ ht => .inr ht) res fun q hq =>
    named_mono (one.pair.preL.trans two.pair.preL) last hq
  have q := q.ends own (firsts _)
    (clean_results ids (clean_cells cells (by rw [emit_store]; exact roots_nodup rm) red) res)
    (clean_results ids (clean_cells cells (by rw [emit_store]; exact roots_nodup rn) redn) resn)
  have here : ((((m₃.emit st.id ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd m₃))).dropActivations
      (ids.map fun i => (i, 0))).strand? st.id)).isSome = true := by
    show ((m₃.emit st.id _).strands.find? (·.id == st.id)).isSome = true
    rw [Machine.emit_strands, OwnStep.joinResults_strands ids res, OwnStep.reduceCells_strands cells red,
      Machine.emit_strands]
    show (m.strand? st.id).isSome = true
    rw [hs]
    rfl
  have p := q.pair.setStrand (Strand.goto { st with steps := st.steps + 1, mode := .run } next)
    (by rw [StepWalk.goto_id]; exact own) (by rw [StepWalk.goto_id]; exact here)
  exact repeats_of (added := []) p own rfl
    (stepAt_of ((joining_shape (ag.ended.trans going) (ag.strand.trans hs) active owes mode).mpr
      ⟨n₂, n₃, (waiting_alike joined).symm.trans free, redn, resn, rfl, rfl⟩) rfl)
    (q.membersL.trans (List.append_nil _).symm) (q.membersR.trans (List.append_nil _).symm)
    (fun x hx => (q.plain _ hx).1 x rfl) (fun t ht => absurd rfl ((q.plain _ ht).2 t))

end Joining

/-! ## The control of a row -/

section Control

variable [Code C P] {c : C} {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {t : Store} {evs : List RowEvent} {ctl : Control P}

/-- What a row's control gives, from the machine after the row's accesses. -/
abbrev control (env : Env) (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (ctl : Control P) (evs : List RowEvent) (t : Store) : StrandStep P :=
  applyControl env.unordered (afterRow m st.id t evs) { st with steps := st.steps + 1 } f callers ctl
    (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)

/-- A row whose control makes no host effect is taken alike where its control
is, from the two machines after the row, which agree on every activation the
control begins. -/
theorem repeats_control
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .run)
    (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl)
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s)
    (grow : ∀ m₁ e, control env m st f callers ctl evs t = .next m₁ e →
      (afterRow m st.id t evs).trace.toList <+: m₁.trace.toList)
    (go : ∀ {Z : Place → Prop} {A : ActId → Prop} (u : Store) (m₁ : Machine P) (e : List Effect),
      control env m st f callers ctl evs t = .next m₁ e →
      Pair Z A (· = st.id) f.origin m n (evs.map RowEvent.toEvKind) (afterRow m st.id t evs)
        (afterRow n st.id u evs) →
      (∀ act, act ∉ m.store.acts → act ∈ m₁.store.acts → A act) →
      ∃ (n₁ : Machine P) (ks : List EvKind) (T : StrandId → Prop) (added : List (StrandId × MemberKey)),
        control env n st f callers ctl evs u = .next n₁ e ∧ Pair Z A T f.origin m n ks m₁ n₁ ∧ T st.id ∧
        e.count .host = 0 ∧ m₁.members = m.members ++ added ∧ n₁.members = n.members ++ added ∧
        (∀ x, EvKind.create x ∉ ks) ∧ ∀ z, EvKind.start z ∈ ks → T z) :
    Repeats c env m m' n (.strand s) := by
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  have ho := originOf_top hs top
  rw [stepRow going hs active owes mode top row] at hn
  obtain ⟨t', run, left⟩ := (Pair.self im.record (· = st.id) f.origin).row (y := st.id) rfl row
    fun _ _ => trivial
  obtain rfl : t = t' := (RowResult.ok.inj (row.symm.trans run)).1
  have p := Pair.start im inn ag
  rw [ho] at p
  obtain ⟨u, run', p⟩ := p.row (y := st.id) rfl row fun x hx =>
    named_mono left.preL (grow m₁ e hn) (named_of left.kinds (access_kind hx))
  obtain ⟨n₁, ks, T, added, right, q, own, quiet, ml, mr, made, begun⟩ := go u m₁ e hn p
    fun act no yes => born no yes
  exact repeats_of q own ho
    (stepAt_of ((stepRow (ag.ended.trans going) (ag.strand.trans hs) active owes mode top run').trans right)
      (turnAlike (fun i hi => absurd hi (by rw [quiet]; exact Nat.not_lt_zero i)) turn))
    ml mr made begun

theorem rowKinds {k : EvKind} (h : k ∈ evs.map RowEvent.toEvKind) :
    (∀ x, k ≠ .create x) ∧ ∀ z, k ≠ .start z := row_plain h

/-- A control that sets the strand's record alone. -/
theorem goRecord {Z : Place → Prop} {A : ActId → Prop} {u : Store} (hs : m.strand? st.id = some st)
    {x : Strand P} (hx : x.id = st.id)
    (h : Pair Z A (· = st.id) f.origin m n (evs.map RowEvent.toEvKind) (afterRow m st.id t evs)
      (afterRow n st.id u evs)) :
    Pair Z A (· = st.id) f.origin m n (evs.map RowEvent.toEvKind) ((afterRow m st.id t evs).setStrand x)
        ((afterRow n st.id u evs).setStrand x) ∧
      ((afterRow m st.id t evs).setStrand x).members = m.members ++ [] ∧
      ((afterRow n st.id u evs).setStrand x).members = n.members ++ [] :=
  ⟨h.setStrand x hx (by rw [hx, afterRow_strand, hs]; rfl),
    (afterRow_members m st.id t evs).trans (List.append_nil _).symm,
    (afterRow_members n st.id u evs).trans (List.append_nil _).symm⟩

/-- A join of every context the activation started is taken alike. -/
theorem repeats_join {next : P}
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .run)
    (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs (.join next))
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  obtain rfl : st.id = s := StepWalk.found_id hs
  refine repeats_control rm rn hs owes mode top row step ag (fun m₁ e ok => ?_) fun u m₁ e ok h _ => ?_
  · simp only [control, applyControl] at ok
    cases ok
    exact List.prefix_refl _
  · simp only [control, applyControl] at ok
    cases ok
    obtain ⟨p, ml, mr⟩ := goRecord (x := { st with
      steps := st.steps + 1, mode := .joining f.children [] next,
      frames := { f with children := [] } :: callers }) hs rfl h
    exact ⟨_, _, _, [], rfl, p, rfl, noHost _, ml, mr, fun x hx => (rowKinds hx).1 x rfl,
      fun z hz => absurd rfl ((rowKinds hz).2 z)⟩

theorem find_alike {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.find?_cons, List.find?_cons, h x List.mem_cons_self,
      find_alike fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-- The strand a join of one binding finds: the running activation's child
whose result goes there. -/
def childOf (m : Machine P) (f : Frame P) (dest : Place) : Option StrandId :=
  f.children.find? fun i =>
    match m.strand? i with
    | some x => x.resultTo == some dest
    | none => false

theorem childOf_alike {dest : Place}
    (same : ∀ i ∈ f.children, (n.strand? i).map (·.resultTo) = (m.strand? i).map (·.resultTo)) :
    childOf m f dest = childOf n f dest := by
  refine find_alike fun i hi => ?_
  have e := same i hi
  cases hm : m.strand? i <;> cases hn : n.strand? i <;> rw [hm, hn] at e
  · cases e
  · cases e
  · dsimp only
    exact congrArg (· == some dest) (Option.some.inj e).symm

theorem childOf_row {u : Store} {dest : Place} : childOf (afterRow m st.id u evs) f dest = childOf m f dest :=
  find_alike fun i _ => by rw [afterRow_strand]

theorem joinOne_shape {accs : List Access} {eff : List Effect} {dest : Place} {next : P} :
    applyControl env m st f callers (.joinOne dest next) accs eff =
      match childOf m f dest with
      | some i =>
        .next (m.setStrand { st with
          mode := .joining [i] [] next, frames := { f with children := f.children.filter (· != i) } :: callers }) eff
      | none => .stop (.stuck "a join of a binding that no context this activation started writes") := rfl

/-- A join of the context of one binding is taken alike. -/
theorem repeats_joinOne {dest : Place} {next : P}
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .run)
    (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs (.joinOne dest next))
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  obtain rfl : st.id = s := StepWalk.found_id hs
  have same := childOf_alike (dest := dest) (ag.children st hs f (by rw [top]; exact List.mem_cons_self))
  refine repeats_control rm rn hs owes mode top row step ag (fun m₁ e ok => ?_) fun u m₁ e ok h _ => ?_
  · rw [control, joinOne_shape] at ok
    split at ok
    · cases ok
      exact List.prefix_refl _
    · cases ok
  · rw [control, joinOne_shape, childOf_row] at ok
    cases found : childOf m f dest with
    | none =>
      rw [found] at ok
      cases ok
    | some i =>
      rw [found] at ok
      cases ok
      obtain ⟨p, ml, mr⟩ := goRecord (x := { st with
        steps := st.steps + 1, mode := .joining [i] [] next,
        frames := { f with children := f.children.filter (· != i) } :: callers }) hs rfl h
      refine ⟨_, _, _, [], ?_, p, rfl, noHost _, ml, mr, fun x hx => (rowKinds hx).1 x rfl,
        fun z hz => absurd rfl ((rowKinds hz).2 z)⟩
      rw [control, joinOne_shape, childOf_row, ← same, found]

end Control

/-! ## The members of a site -/

/-- The strands an origin whose count of starts is `low` has not started. -/
def Fresh (o : StrandId) (low : Nat) (t : StrandId) : Prop := ∃ j, low ≤ j ∧ t = o ++ [j]

theorem fresh_absent (h : Inv m) {t : StrandId} (ht : Fresh o (m.counts o).started t) :
    m.strand? t = none ∧ (t, 0) ∉ m.store.acts := by
  obtain ⟨j, hj, rfl⟩ := ht
  constructor
  · cases hy : m.strand? (o ++ [j]) with
    | none => rfl
    | some z =>
      have r := h.ids z (List.mem_of_find?_eq_some hy)
      rw [StepWalk.found_id hy] at r
      exact absurd (r o _ (List.prefix_refl _)) (Nat.not_lt.mpr hj)
  · intro mem
    exact absurd ((h.acts _ mem).2 o _ (List.prefix_refl _)) (Nat.not_lt.mpr hj)

/-- New strands and members beside those the two compare. -/
theorem members_agree (h : Agree Z A T o m n) (new : List (Strand P)) (xs ys : List (StrandId × MemberKey)) :
    Agree Z A T o { m with strands := m.strands ++ new, members := xs }
      { n with strands := n.strands ++ new, members := ys } := by
  refine ⟨h.recordL, h.recordR, h.ended, h.counts, fun t ht => ?_, h.places, fun act ha =>
    ⟨(h.acts act ha).live, (h.acts act ha).roots, (h.acts act ha).ended⟩⟩
  have e := h.strands t ht
  unfold Machine.strand? at e ⊢
  show (m.strands ++ new).find? _ = (n.strands ++ new).find? _
  rw [List.find?_append, List.find?_append, e]

/-- Members leave the activations and the strands there were. -/
theorem starts_keep {site : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
      (∀ act ∈ m.store.acts, act ∈ (startMembers m y o site cells r k entries).1.store.acts) ∧
      ∀ t, (m.strand? t).isSome = true → ((startMembers m y o site cells r k entries).1.strand? t).isSome = true
  | [], _, _ => ⟨fun _ h => h, fun _ h => h⟩
  | (entry, args) :: rest, m, k => by
    rw [startMembers_cons]
    obtain ⟨acts, strands⟩ := starts_keep rest (startNext m y o site cells r k entry args) (k + 1)
    refine ⟨fun act h => acts act ?_, fun t h => strands t ?_⟩
    · unfold startNext
      rw [emit_store]
      show act ∈ (bindArgs m.store _ _).acts
      rw [(bindArgs_roots _ _ _).1]
      exact List.mem_cons_of_mem _ h
    · obtain ⟨z, e, _⟩ := OwnStep.startNext_strands m y o site cells r k entry args
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      unfold Machine.strand? at hx ⊢
      rw [e, find?_append_some hx]
      rfl

theorem starts_first {site k : Nat} {cells : List Cell} {r : StrandReach} {entry : P}
    {args : List (String × Held)} {rest : List (P × List (String × Held))} :
    (o ++ [(m.counts o).started], 0) ∈
      (startMembers m y o site cells r k ((entry, args) :: rest)).1.store.acts := by
  rw [startMembers_cons]
  refine (starts_keep rest _ _).1 _ ?_
  unfold startNext
  rw [emit_store]
  show _ ∈ (bindArgs m.store _ _).acts
  rw [(bindArgs_roots _ _ _).1]
  exact List.mem_cons_self

/-- The strands of a site's members, the first and the rest. -/
theorem starts_ids {site k : Nat} {cells : List Cell} {r : StrandReach} {entry : P}
    {args : List (String × Held)} {rest : List (P × List (String × Held))} :
    (startMembers m y o site cells r k ((entry, args) :: rest)).2 =
      (o ++ [(m.counts o).started]) ::
        (startMembers (startNext m y o site cells r k entry args) y o site cells r (k + 1) rest).2 := rfl

/-- The members of a site whose permission is taken start alike. -/
theorem startsAlike {site low : Nat} {cells : List Cell} {r : StrandReach} :
    ∀ (entries : List (P × List (String × Held))) {m n : Machine P} {ks : List EvKind} {k : Nat},
      Pair Z A T o a b ks m n → T y → low ≤ (m.counts o).started → (∀ t, Fresh o low t → T t) →
      (∀ t, Fresh o low t → (t, 0) ∈ (startMembers m y o site cells r k entries).1.store.acts → A (t, 0)) →
      ∃ new added, Pair Z A T o a b (ks ++ new) (startMembers m y o site cells r k entries).1
          (startMembers n y o site cells r k entries).1 ∧
        (startMembers m y o site cells r k entries).2 = (startMembers n y o site cells r k entries).2 ∧
        (startMembers m y o site cells r k entries).1.members = m.members ++ added ∧
        (startMembers n y o site cells r k entries).1.members = n.members ++ added ∧
        (∀ x, EvKind.create x ∉ new) ∧ ∀ z, EvKind.start z ∈ new → T z
  | [], _, _, _, _, h, _, _, _, _ =>
    ⟨[], [], by rw [List.append_nil]; exact h, rfl, (List.append_nil _).symm, (List.append_nil _).symm,
      fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | (entry, args) :: rest, m, n, ks, k, h, hy, hl, ht, ha => by
    have same := h.agree.counts
    have mine : Fresh o low (o ++ [(m.counts o).started]) := ⟨_, hl, rfl⟩
    have next : Pair Z A T o a b
        (ks ++ (.start (o ++ [(m.counts o).started]) :: bindEvents (o ++ [(m.counts o).started], 0) args))
        (startNext m y o site cells r k entry args) (startNext n y o site cells r k entry args) := by
      unfold startNext startBase
      dsimp only
      rw [← same]
      have g := bind_agree h.agree (ha _ mine starts_first)
        (args ++ ((List.range cells.length).zip cells).filterMap fun (i, cl) =>
          cl.family.initialCopy.map fun x => (copyName i, x))
      refine Pair.emit (h.silent ?_ ?_ ?_) hy _
      · refine Agree.setCounts ?_ _
        exact members_agree g _ _ _
      · rfl
      · rfl
    have count : low ≤ ((startNext m y o site cells r k entry args).counts o).started := by
      unfold startNext startBase
      rw [StepWalk.counts_emit, StepWalk.counts_setCounts]
      exact Nat.le_succ_of_le hl
    obtain ⟨new, added, p, ids, ml, mr, made, begun⟩ := startsAlike rest (k := k + 1) next hy count ht ha
    have nl : (startNext m y o site cells r k entry args).members =
        m.members ++ [(o ++ [(m.counts o).started], { origin := o, site, index := k, taken := true })] := by
      unfold startNext
      rw [emit_members]
      rfl
    have nr : (startNext n y o site cells r k entry args).members =
        n.members ++ [(o ++ [(m.counts o).started], { origin := o, site, index := k, taken := true })] := by
      unfold startNext
      rw [emit_members, same]
      rfl
    refine ⟨(.start (o ++ [(m.counts o).started]) :: bindEvents (o ++ [(m.counts o).started], 0) args) ++ new,
      (o ++ [(m.counts o).started], { origin := o, site, index := k, taken := true }) :: added, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← List.append_assoc]
      exact p
    · rw [starts_ids, starts_ids, ids, same]
    · refine ml.trans ?_
      rw [nl, List.append_assoc]
      rfl
    · refine mr.trans ?_
      rw [nr, List.append_assoc]
      rfl
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with hx | hx
        · cases hx
        · exact (bind_plain hx).1 x rfl
      · exact made x hx
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_cons.mp hz with hz | hz
        · cases hz
          exact ht _ mine
        · exact absurd rfl ((bind_plain hz).2 z)
      · exact begun z hz

/-- Members executed in order leave the activations there were. -/
theorem inOrder_keep {site : Nat} : ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat),
    ∀ act ∈ m.store.acts, act ∈ (inOrderMembers m o site k entries).1.store.acts
  | [], _, _, _, h => h
  | (entry, args) :: rest, m, k, act, h => by
    rw [inOrderMembers_cons]
    refine inOrder_keep rest (inOrderNext m o site k args) (k + 1) act ?_
    show act ∈ (bindArgs m.store _ _).acts
    rw [(bindArgs_roots _ _ _).1]
    exact List.mem_cons_of_mem _ h

theorem inOrder_first {site k : Nat} {entry : P} {args : List (String × Held)}
    {rest : List (P × List (String × Held))} :
    (o ++ [(m.counts o).started], 0) ∈ (inOrderMembers m o site k ((entry, args) :: rest)).1.store.acts := by
  rw [inOrderMembers_cons]
  refine inOrder_keep rest (inOrderNext m o site k args) (k + 1) _ ?_
  show _ ∈ (bindArgs m.store _ _).acts
  rw [(bindArgs_roots _ _ _).1]
  exact List.mem_cons_self

/-- The members of a site executed in order begin alike. -/
theorem inOrderAlike {site low : Nat} :
    ∀ (entries : List (P × List (String × Held))) {m n : Machine P} {ks : List EvKind} {k : Nat},
      Pair Z A T o a b ks m n → low ≤ (m.counts o).started →
      (∀ t, Fresh o low t → (t, 0) ∈ (inOrderMembers m o site k entries).1.store.acts → A (t, 0)) →
      ∃ added, Pair Z A T o a b ks (inOrderMembers m o site k entries).1 (inOrderMembers n o site k entries).1 ∧
        (inOrderMembers m o site k entries).2 = (inOrderMembers n o site k entries).2 ∧
        (inOrderMembers m o site k entries).1.members = m.members ++ added ∧
        (inOrderMembers n o site k entries).1.members = n.members ++ added
  | [], _, _, _, _, h, _, _ =>
    ⟨[], h, rfl, (List.append_nil _).symm, (List.append_nil _).symm⟩
  | (entry, args) :: rest, m, n, ks, k, h, hl, ha => by
    have same := h.agree.counts
    have next : Pair Z A T o a b ks (inOrderNext m o site k args) (inOrderNext n o site k args) := by
      unfold inOrderNext
      rw [← same]
      have g := bind_agree h.agree (ha _ ⟨_, hl, rfl⟩ inOrder_first) args
      have g : Agree Z A T o
          { m with store := bindArgs m.store (o ++ [(m.counts o).started], 0) args,
                   members := m.members ++
                     [(o ++ [(m.counts o).started], { origin := o, site, index := k, taken := false })] }
          { n with store := bindArgs n.store (o ++ [(m.counts o).started], 0) args,
                   members := n.members ++
                     [(o ++ [(m.counts o).started], { origin := o, site, index := k, taken := false })] } :=
        ⟨g.recordL, g.recordR, g.ended, g.counts, g.strands, g.places, fun act ha =>
          ⟨(g.acts act ha).live, (g.acts act ha).roots, (g.acts act ha).ended⟩⟩
      exact h.silent (g.setCounts _) rfl rfl
    have count : low ≤ ((inOrderNext m o site k args).counts o).started := by
      unfold inOrderNext
      rw [StepWalk.counts_setCounts]
      exact Nat.le_succ_of_le hl
    obtain ⟨added, p, frames, ml, mr⟩ := inOrderAlike rest (k := k + 1) next count
      (by rw [inOrderMembers_cons] at ha; exact ha)
    refine ⟨(o ++ [(m.counts o).started], { origin := o, site, index := k, taken := false }) :: added, ?_, ?_, ?_, ?_⟩
    · rw [inOrderMembers_cons, inOrderMembers_cons]
      exact p
    · rw [inOrderMembers_cons, inOrderMembers_cons]
      dsimp only
      rw [frames, same]
    · rw [inOrderMembers_cons]
      refine ml.trans ?_
      show (m.members ++ [_]) ++ added = _
      rw [List.append_assoc]
      rfl
    · rw [inOrderMembers_cons]
      refine mr.trans ?_
      show (n.members ++ [_]) ++ added = _
      rw [List.append_assoc, ← same]
      rfl

/-! ## An overlap site -/

section Overlap

variable {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {members : List (P × List (String × Held))} {cells : List Cell} {next : P} {accs : List Access}
  {eff : List Effect}

/-- The machine at an overlap site, its origin's count of sites raised. -/
def atSite (m : Machine P) (o : StrandId) : Machine P :=
  m.setCounts o { m.counts o with sites := (m.counts o).sites + 1 }

theorem taken_shape (taken : env.overlap f.origin (m.counts f.origin).sites = true) :
    applyControl env m st f callers (.overlap members cells next) accs eff =
      .next ((startMembers (atSite m f.origin) st.id f.origin (m.counts f.origin).sites cells st.reach 0
          members).1.setStrand
        { st with mode := .joining (startMembers (atSite m f.origin) st.id f.origin (m.counts f.origin).sites cells
          st.reach 0 members).2 cells next }) eff := by
  unfold applyControl
  dsimp only
  exact ite_eq_left taken

/-- The events that bind the parameters of members executed in order. -/
def bindings (fs : List (Frame P)) (members : List (P × List (String × Held))) : List EvKind :=
  (fs.zip members).flatMap fun (g, (_, args)) => bindEvents g.act args

theorem inOrder_shape (no : ¬ env.overlap f.origin (m.counts f.origin).sites = true) :
    applyControl env m st f callers (.overlap members cells next) accs eff =
      .next (((inOrderMembers (atSite m f.origin) f.origin (m.counts f.origin).sites 0 members).1.emit st.id
          (bindings (inOrderMembers (atSite m f.origin) f.origin (m.counts f.origin).sites 0 members).2
            members)).setStrand
        { st with frames := (inOrderMembers (atSite m f.origin) f.origin (m.counts f.origin).sites 0 members).2 ++
          { f with point := next } :: callers }) eff := by
  unfold applyControl
  dsimp only
  exact ite_eq_right no

theorem bindings_plain {fs : List (Frame P)} : ∀ k ∈ bindings fs members, Plain k := by
  intro k hk
  obtain ⟨⟨_, _, _⟩, _, hk⟩ := List.mem_flatMap.mp hk
  exact bind_plain hk

/-- An overlap site is taken alike, under either choice. -/
theorem repeats_overlap [Code C P] {c : C} {t : Store} {evs : List RowEvent}
    (rm : Reaches c env.unordered (Machine.start c) m) (rn : Reaches c env.unordered (Machine.start c) n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .run)
    (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs (.overlap members cells next))
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  obtain rfl : st.id = s := StepWalk.found_id hs
  have im := inv_reaches rm (inv_start c)
  have inn := inv_reaches rn (inv_start c)
  have countM : ∀ v, (afterRow m st.id v evs).counts f.origin = m.counts f.origin :=
    fun v => afterRow_counts _ _ _ _ _
  have here : ((atSite (afterRow m st.id t evs) f.origin).strand? st.id).isSome = true := by
    show ((afterRow m st.id t evs).strand? st.id).isSome = true
    rw [afterRow_strand, hs]
    rfl
  have low : (m.counts f.origin).started ≤
      ((atSite (afterRow m st.id t evs) f.origin).counts f.origin).started := by
    unfold atSite
    rw [StepWalk.counts_setCounts, countM]
    exact Nat.le_refl _
  have record : (atSite (afterRow m st.id t evs) f.origin).record = true := by
    obtain ⟨_, _, w⟩ := (Pair.self im.record (· = st.id) f.origin).row (y := st.id) rfl row fun _ _ => trivial
    exact w.agree.recordL
  have site : ∀ {Z : Place → Prop} {A : ActId → Prop} {u : Store},
      Pair Z A (· = st.id) f.origin m n (evs.map RowEvent.toEvKind) (afterRow m st.id t evs)
        (afterRow n st.id u evs) →
      m.counts f.origin = n.counts f.origin ∧
        Pair Z A (fun z => z = st.id ∨ Fresh f.origin (m.counts f.origin).started z) f.origin m n
          (evs.map RowEvent.toEvKind) (atSite (afterRow m st.id t evs) f.origin)
          (atSite (afterRow n st.id u evs) f.origin) := by
    intro Z A u h
    have same : m.counts f.origin = n.counts f.origin := by
      have e := h.agree.counts
      rw [afterRow_counts, afterRow_counts] at e
      exact e
    refine ⟨same, ?_⟩
    have p : Pair Z A (fun z => z = st.id ∨ Fresh f.origin (m.counts f.origin).started z) f.origin m n
        (evs.map RowEvent.toEvKind) (afterRow m st.id t evs) (afterRow n st.id u evs) :=
      pair_strands h fun z hz => hz.elim (h.agree.strands z) fun hz => by
        rw [afterRow_strand, afterRow_strand, (fresh_absent im hz).1, (fresh_absent inn (same ▸ hz)).1]
    unfold atSite
    rw [← p.agree.counts]
    exact p.silent (p.agree.setCounts _) rfl rfl
  by_cases taken : env.unordered.overlap f.origin (m.counts f.origin).sites = true
  · refine repeats_control rm rn hs owes mode top row step ag (fun m₁ e ok => ?_) fun u m₁ e ok h fresh => ?_
    · rw [control, taken_shape (by rw [countM]; exact taken)] at ok
      cases ok
      obtain ⟨_, _, p, _⟩ := startsAlike (y := st.id) (low := 0) (site := ((afterRow m st.id t evs).counts f.origin).sites)
        (cells := cells) (r := st.reach) members (k := 0) (Pair.self record (fun _ => True) f.origin) trivial
        (Nat.zero_le _) (fun _ _ => trivial) (fun _ _ _ => trivial)
      exact p.preL
    · obtain ⟨same, p⟩ := site h
      rw [control, taken_shape (by rw [countM]; exact taken)] at ok
      cases ok
      obtain ⟨new, added, q, ids, ml, mr, made, begun⟩ := startsAlike (y := st.id)
        (low := (m.counts f.origin).started) (site := ((afterRow m st.id t evs).counts f.origin).sites)
        (cells := cells) (r := st.reach) members (k := 0) p (.inl rfl) low (fun _ hz => .inr hz)
        (fun z hz mem => fresh _ (fresh_absent im hz).2 mem)
      refine ⟨_, _, _, added, ?_, q.setStrand { st with
          steps := st.steps + 1
          mode := .joining (startMembers (atSite (afterRow m st.id t evs) f.origin) st.id f.origin
            ((afterRow m st.id t evs).counts f.origin).sites cells st.reach 0 members).2 cells next } (.inl rfl)
          ((starts_keep members _ 0).2 _ here), .inl rfl, noHost _, ?_, ?_, ?_, ?_⟩
      · rw [control, taken_shape (by rw [afterRow_counts, ← same]; exact taken), ← h.agree.counts]
        exact congrArg (fun z => StrandStep.next (Machine.setStrand _ { st with
          steps := st.steps + 1, mode := .joining z cells next }) _) ids.symm
      · exact ml.trans (congrArg (· ++ added) (afterRow_members m st.id t evs))
      · exact mr.trans (congrArg (· ++ added) (afterRow_members n st.id u evs))
      · intro x hx
        exact (List.mem_append.mp hx).elim (fun hx => (rowKinds hx).1 x rfl) (made x)
      · intro z hz
        exact (List.mem_append.mp hz).elim (fun hz => absurd rfl ((rowKinds hz).2 z)) (begun z)
  · refine repeats_control rm rn hs owes mode top row step ag (fun m₁ e ok => ?_) fun u m₁ e ok h fresh => ?_
    · rw [control, inOrder_shape (by rw [countM]; exact taken)] at ok
      cases ok
      obtain ⟨_, p, _⟩ := inOrderAlike (low := 0) (site := ((afterRow m st.id t evs).counts f.origin).sites)
        members (k := 0) (Pair.self record (fun _ => True) f.origin) (Nat.zero_le _) (fun _ _ _ => trivial)
      exact p.preL.trans (emit_grows p.agree.recordL st.id _)
    · obtain ⟨same, p⟩ := site h
      rw [control, inOrder_shape (by rw [countM]; exact taken)] at ok
      cases ok
      obtain ⟨added, q, frames, ml, mr⟩ := inOrderAlike
        (low := (m.counts f.origin).started) (site := ((afterRow m st.id t evs).counts f.origin).sites)
        members (k := 0) p low (fun z hz mem => fresh _ (fresh_absent im hz).2 (by
          show (z, 0) ∈ ((inOrderMembers _ _ _ _ _).1.emit st.id _).store.acts
          rw [emit_store]
          exact mem))
      have q := q.emit (y := st.id) (.inl rfl) (bindings (inOrderMembers (atSite (afterRow m st.id t evs) f.origin)
        f.origin ((afterRow m st.id t evs).counts f.origin).sites 0 members).2 members)
      refine ⟨_, _, _, added, ?_, q.setStrand { st with
          steps := st.steps + 1
          frames := (inOrderMembers (atSite (afterRow m st.id t evs) f.origin) f.origin
            ((afterRow m st.id t evs).counts f.origin).sites 0 members).2 ++ { f with point := next } :: callers }
          (.inl rfl) ?_, .inl rfl, noHost _, ?_, ?_, ?_, ?_⟩
      · rw [control, inOrder_shape (by rw [afterRow_counts, ← same]; exact taken), ← h.agree.counts, ← frames]
      · show ((Machine.emit _ st.id _).strands.find? (·.id == st.id)).isSome = true
        rw [Machine.emit_strands, OwnStep.inOrderMembers_strands]
        exact here
      · exact (emit_members _ _ _).trans (ml.trans (congrArg (· ++ added) (afterRow_members m st.id t evs)))
      · exact (emit_members _ _ _).trans (mr.trans (congrArg (· ++ added) (afterRow_members n st.id u evs)))
      · intro x hx
        exact (List.mem_append.mp hx).elim (fun hx => (rowKinds hx).1 x rfl)
          fun hx => (bindings_plain _ hx).1 x rfl
      · intro z hz
        exact (List.mem_append.mp hz).elim (fun hz => absurd rfl ((rowKinds hz).2 z))
          fun hz => absurd rfl ((bindings_plain _ hz).2 z)

end Overlap

end FrameSites

open FrameSample FrameSites in
/-- The frame of reads at the steps of the class of sites. -/
theorem frameRepeatsSites : FrameRepeatsSites := by
  intro C P _ c env m m' n s rm rn cls step ag
  cases s with
  | host s => exact absurd (show StepClass.rows = .sites from cls) (by decide)
  | terminate => exact absurd (show StepClass.rows = .sites from cls) (by decide)
  | strand s =>
    have cls : stepClass c m s = .sites := cls
    obtain ⟨_, _, hn, _, _⟩ := stepAt_next step
    obtain ⟨_, ⟨st, hs, _⟩, _⟩ := stepStrand_next_shape hn
    cases owes : st.pending with
    | cons p rest =>
      simp only [stepClass, hs, owes] at cls
      cases p <;> cases cls
    | nil =>
      cases mode : st.mode with
      | joining ids cells next => exact repeats_joining rm rn hs owes mode step ag
      | host => simp [stepClass, hs, owes, mode] at cls
      | atomic => simp [stepClass, hs, owes, mode] at cls
      | run =>
        cases top : st.frames with
        | nil => simp [stepClass, hs, owes, mode, top] at cls
        | cons f callers =>
          cases row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
          | stuck why => simp [stepClass, hs, owes, mode, top, row] at cls
          | ok t evs ctl =>
            simp only [stepClass, hs, owes, mode, top, row] at cls
            cases ctl with
            | start => exact repeats_start rm rn hs owes mode top row step ag
            | join => exact repeats_join rm rn hs owes mode top row step ag
            | joinOne => exact repeats_joinOne rm rn hs owes mode top row step ag
            | overlap => exact repeats_overlap rm rn hs owes mode top row step ag
            | _ => cases cls

end Kernel
