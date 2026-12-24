import Whitefoot.ConcurrencyProof.FrameReach
import Whitefoot.ConcurrencyProof.JoinChildWalk
import Whitefoot.RelProofs

/-!
# Block G1 of part L12's proofs (#828)

Proves `GuardHoldsAtEffect` and `GuardChangesOnlyByWrites`.

One walk over a strand's step (`strandLog`) gives what both need: the only
step that adds the event of an atomic statement's effect is the statement's
point, where the guard was true; a step changes a one-word cell's count of
claims only by a claim it records; and the record of a strand in an atomic
statement keeps the frame it began in, and holds a value for each word it has
read (`Fine`). The second statement also takes `FrameReach.kept`: no step of
another source ends an activation whose binding the guard's test reads.
-/

namespace Kernel
namespace Guards

open FrameStep (Bound)

variable {C P : Type}

/-! ## What a step records, claims and leaves -/

/-- Whether an event is an atomic statement's effect. -/
def isPoint : EvKind → Bool
  | .atomicEffect _ => true
  | _ => false

/-- The kinds of the events recorded. -/
def kinds (m : Machine P) : List EvKind := m.trace.toList.map (·.kind)

/-- A record that, in an atomic statement, has a frame and one value for each
word of the guard it has read, each a one-word cell's. -/
def Fine (x : Strand P) : Prop :=
  ∀ o h seen next, x.mode = .atomic o h seen next →
    x.frames ≠ [] ∧ seen.length ≤ h.words.length ∧
      ∀ i p, i < seen.length → h.words[i]? = some p → ∃ w, p.root = .word w

theorem Fine.of {x : Strand P} (h : ∀ o a seen next, x.mode ≠ .atomic o a seen next) : Fine x :=
  fun o a seen next e => absurd e (h o a seen next)

/-- Each object keeps its count of claims, unless an event of `ks` claims it. -/
def Counted (ks : List EvKind) (m n : Machine P) : Prop :=
  ∀ w ob, m.obj? w = some ob → ∃ ob', n.obj? w = some ob' ∧
    (ob'.claims = ob.claims ∨ ∃ a : Access, .access a ∈ ks ∧ a.writes = true ∧ a.place.root = .word w)

/-- What the operations of a step do from `m` to `n`: they add events, none
of them an atomic statement's effect where `q` holds, count claims by what
they add, and keep each record `Fine`. -/
structure Log (q : Bool) (m n : Machine P) : Prop where
  record : n.record = m.record
  fine : (∀ y ∈ m.strands, Fine y) → ∀ y ∈ n.strands, Fine y
  log : m.record = true → ∃ ks, kinds n = kinds m ++ ks ∧ (q = true → ∀ k ∈ ks, isPoint k = false) ∧
    Counted ks m n

namespace Log

variable {q : Bool} {m n u : Machine P} {y : StrandId} {hs : List ObjId}

theorem trans (h : Log q m u) (k : Log q u n) : Log q m n := by
  refine ⟨k.record.trans h.record, fun f => k.fine (h.fine f), fun hr => ?_⟩
  obtain ⟨ks, e, no, count⟩ := h.log hr
  obtain ⟨ks', e', no', count'⟩ := k.log (h.record.trans hr)
  refine ⟨ks ++ ks', by rw [e', e, List.append_assoc], fun hq k hk => ?_, fun w ob look => ?_⟩
  · rcases List.mem_append.mp hk with old | new
    · exact no hq k old
    · exact no' hq k new
  · obtain ⟨ob₁, look₁, same⟩ := count w ob look
    obtain ⟨ob₂, look₂, same'⟩ := count' w ob₁ look₁
    refine ⟨ob₂, look₂, ?_⟩
    rcases same with e₁ | ⟨a, ha, wr, root⟩
    · rcases same' with e₂ | ⟨a, ha, wr, root⟩
      · exact .inl (e₂.trans e₁)
      · exact .inr ⟨a, List.mem_append_right _ ha, wr, root⟩
    · exact .inr ⟨a, List.mem_append_left _ ha, wr, root⟩

/-- An operation that touches none of what a log reads. -/
theorem same (trace : n.trace = m.trace) (record : n.record = m.record) (objects : n.objects = m.objects)
    (strands : n.strands = m.strands) : Log q m n := by
  refine ⟨record, fun f => by rw [strands]; exact f, fun _ => ⟨[], ?_, fun _ _ h => (by cases h), fun w ob look => ?_⟩⟩
  · unfold kinds
    rw [trace, List.append_nil]
  · refine ⟨ob, ?_, .inl rfl⟩
    unfold Machine.obj? at look ⊢
    rw [objects]
    exact look

theorem refl : Log q m m := same rfl rfl rfl rfl

theorem emit_objects (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).objects = m.objects := by
  unfold Machine.emit
  split <;> rfl

theorem emit_record (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).record = m.record := by
  unfold Machine.emit
  split <;> rfl

theorem emit_kinds (m : Machine P) (y : StrandId) (ks : List EvKind) (hr : m.record = true) :
    kinds (m.emit y ks) = kinds m ++ ks := by
  rw [FrameStep.emit_eq m y ks hr]
  unfold kinds
  show ((m.trace ++ (FrameStep.emitted m y ks).toArray).toList).map (·.kind) = _
  rw [FrameStep.trace_toList_append, List.map_append]
  congr 1
  unfold FrameStep.emitted
  rw [List.map_map]
  exact List.map_id ks

theorem emit (y : StrandId) (ks : List EvKind) (no : q = true → ∀ k ∈ ks, isPoint k = false) :
    Log q m (m.emit y ks) := by
  refine ⟨emit_record m y ks, fun f => by rw [Machine.emit_strands]; exact f, fun hr =>
    ⟨ks, emit_kinds m y ks hr, no, fun w ob look => ⟨ob, ?_, .inl rfl⟩⟩⟩
  unfold Machine.obj? at look ⊢
  rw [emit_objects]
  exact look

/-- One event that is no effect. -/
theorem one (y : StrandId) (k : EvKind) (no : isPoint k = false) : Log q m (m.emit y [k]) :=
  emit y [k] fun _ k' hk => by rw [List.mem_singleton.mp hk]; exact no

theorem set {X : Strand P} (fx : Fine X) : Log q m (m.setStrand X) := by
  refine ⟨rfl, fun f y hy => ?_, fun _ => ⟨[], (List.append_nil _).symm, fun _ _ h => (by cases h),
    fun w ob look => ⟨ob, look, .inl rfl⟩⟩⟩
  rcases FrameStep.setStrand_mem hy with rfl | old
  · exact fx
  · exact f y old

/-- The same after other operations, so that the record set is known first. -/
theorem put {X : Strand P} (h : Log q m u) (fx : Fine X) : Log q m (u.setStrand X) := h.trans (set fx)

theorem born {z : Strand P} (trace : n.trace = m.trace) (record : n.record = m.record)
    (objects : n.objects = m.objects) (strands : n.strands = m.strands ++ [z]) (fz : Fine z) : Log q m n := by
  refine ⟨record, fun f y hy => ?_, (same (q := q) (n := { n with strands := m.strands }) trace record objects rfl).log⟩
  rw [strands] at hy
  rcases List.mem_append.mp hy with old | new
  · exact f y old
  · rw [List.mem_singleton.mp new]
    exact fz

/-- A change of an object that keeps its count of claims. -/
theorem touch {o : ObjId} {ob v : Obj} (look : m.obj? o = some ob) (keep : v.claims = ob.claims) :
    Log q m (m.setObj o v) := by
  refine ⟨rfl, fun f => f, fun _ => ⟨[], (List.append_nil _).symm, fun _ _ h => (by cases h), fun w ob' look' => ?_⟩⟩
  by_cases e : w = o
  · subst e
    cases look.symm.trans look'
    exact ⟨v, by rw [ChildWalk.obj?_setObj_self, look]; rfl, .inl keep⟩
  · exact ⟨ob', by rw [FrameStep.obj?_setObj_other m v e]; exact look', .inl rfl⟩

theorem write {p : Place} {v : Held} (ok : lifecycleWrite m y hs p v = .ok n) : Log q m n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ _
    cases ok
    refine (same (m := m) (n := { m with store := t }) rfl rfl rfl rfl).trans (emit _ _ fun _ k hk => ?_)
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
    cases e <;> rfl
  · cases ok

theorem pairs : ∀ {ps : List (Place × Held)} {m : Machine P}, writePairs m y hs ps = .ok n → Log q m n
  | [], m, ok => by
    cases ok
    exact refl
  | (p, v) :: ps, m, ok => by
    rw [writePairs] at ok
    split at ok
    · rename_i b hw
      exact (write hw).trans (pairs ok)
    · cases ok

theorem create {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {p : Place}
    (ok : Kernel.create m y hs o k w v p = .ok n) : Log q m n := by
  simp only [Kernel.create] at ok
  refine Log.trans (Log.trans ?_ (emit y _ fun _ k' hk => ?_)) (write ok)
  · refine ⟨rfl, fun f => f, fun _ => ⟨[], (List.append_nil _).symm, fun _ _ h => (by cases h), fun i ob look => ?_⟩⟩
    refine ⟨ob, ?_, .inl rfl⟩
    unfold Machine.obj? at look ⊢
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp look
    show ((m.objects ++ [_]).find? _).map _ = _
    rw [FrameStep.find?_append_some he]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl

theorem share {o : ObjId} {p : Place} (ok : Kernel.share m y hs o p = .ok n) : Log q m n := by
  unfold Kernel.share at ok
  split at ok
  · rename_i ob look
    split at ok
    · exact ((touch look (by rfl)).trans (one y (.share o) rfl)).trans (write ok)
    · cases ok
  · cases ok

theorem begin {o : ObjId} (ok : beginStatement m y o = .ok n) : Log q m n := by
  unfold beginStatement at ok
  split at ok
  · rename_i ob look
    split at ok
    · cases ok
      exact (touch look (by rfl)).trans (one y (.atomicBegin o) rfl)
    · cases ok
  · cases ok

theorem endOne {o : ObjId} {r : Option Place} {ps : List Pending} (ok : endHandle m y o r = .ok (n, ps)) :
    Log q m n := by
  simp only [endHandle] at ok
  split at ok
  · cases ok
  · rename_i ob look
    split at ok
    · cases ok
    · split at ok <;>
      · cases ok
        exact (touch look (by rfl)).trans (one y (.handleEnd o) rfl)

theorem endMany : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    endHandles m y os = .ok (n, ps) → Log q m n
  | [], m, _, ok => by
    cases ok
    exact refl
  | o :: os, m, _, ok => by
    rw [endHandles] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact (endOne first).trans (endMany rest)

theorem complete : ∀ {os : List ObjId} {m : Machine P} {ps : List Pending},
    completeStatement m y os = .ok (n, ps) → Log q m n
  | [], m, _, ok => by
    cases ok
    exact refl
  | o :: os, m, _, ok => by
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i m₁ p₁ first
      split at ok
      · cases ok
      · rename_i m₂ p₂ rest
        cases ok
        exact ((one y (.atomicEnd o) rfl).trans (endOne first)).trans (complete rest)

/-- Accesses and other events that are no effect, over another store. -/
theorem stores (t : Store) (y : StrandId) (ks : List EvKind) (no : ∀ k ∈ ks, isPoint k = false) :
    Log q m (({ m with store := t } : Machine P).emit y ks) :=
  (same (m := m) (n := { m with store := t }) rfl rfl rfl rfl).trans (emit y ks fun _ => no)

theorem close {h d : Place} {ps : List Pending} (ok : Kernel.close m y hs h d = .ok (n, ps)) : Log q m n := by
  simp only [Kernel.close] at ok
  split at ok
  · refine (stores _ y _ fun k hk => ?_).trans (endOne ok)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  · cases ok
  · cases ok

theorem release {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m y p = .ok (n, ps)) : Log q m n := by
  simp only [Kernel.release] at ok
  split at ok
  · rename_i x t get put
    have base : Log q m (({ m with store := t } : Machine P).emit y [.access { kind := .consume, place := p }]) :=
      stores t y _ fun k hk => by rw [List.mem_singleton.mp hk]; rfl
    cases x with
    | owned v =>
      simp only at ok
      split at ok
      · exact base.trans (endMany ok)
      · exact (base.trans (one y _ rfl)).trans (endMany ok)
    | _ => cases ok; exact base
  · cases ok

theorem life {o : ObjId} {r : Option Place} {ps : List Pending} (ok : endOfLife m y o r = .ok (n, ps)) :
    Log q m n := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · rename_i ob look
    have base : Log q m ((m.setObj o { ob with live := false }).emit y [.endOfLife o r.isSome]) :=
      (touch look (by rfl)).trans (one y _ rfl)
    split at ok
    · cases ok
    · split at ok
      · split at ok
        · cases ok
          exact base
        · cases ok
      · split at ok
        · cases ok
        · split at ok
          · cases ok
          · split at ok
            · cases ok
            · cases ok
              refine base.trans (stores _ y _ fun k hk => ?_)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl <;> rfl

theorem reads {acts : List ActId} {i : Nat} : ∀ k ∈ acts.map fun a =>
    EvKind.access { kind := .read, place := copyPlace a i }, isPoint k = false := by
  intro k hk
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
  rfl

theorem reduceOne {r : StrandReach} {acts : List ActId} {i : Nat} {cl : Cell}
    (ok : reduceCell m y r acts i cl = .ok n) : Log q m n := by
  simp only [reduceCell] at ok
  split at ok
  · split at ok
    · split at ok
      · cases ok
      · refine (emit y _ fun _ k hk => ?_).trans (write ok)
        rcases List.mem_cons.mp hk with rfl | later
        · rfl
        · exact reads k later
    · cases ok
  · split at ok
    · exact (emit y _ fun _ => reads).trans (write ok)
    · cases ok
      exact emit y _ fun _ => reads

theorem reduceAll {r : StrandReach} {acts : List ActId} :
    ∀ {cells : List Cell} {m : Machine P} {i : Nat}, reduceCells m y r acts i cells = .ok n → Log q m n
  | [], m, _, ok => by
    cases ok
    exact refl
  | cl :: cs, m, i, ok => by
    rw [reduceCells] at ok
    split at ok
    · rename_i _ first
      exact (reduceOne first).trans (reduceAll ok)
    · cases ok

theorem results {r : StrandReach} : ∀ {ids : List StrandId} {m : Machine P},
    joinResults m y r ids = .ok n → Log q m n
  | [], m, ok => by
    cases ok
    exact refl
  | i :: is, m, ok => by
    rw [joinResults] at ok
    split at ok
    · split at ok
      · split at ok
        · rename_i _ hw
          exact (write hw).trans (results ok)
        · cases ok
      · cases ok
      · exact results ok
    · exact results ok

theorem args (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, isPoint k = false := by
  intro k hk
  obtain ⟨⟨x, v⟩, _, he⟩ := List.mem_filterMap.mp hk
  obtain ⟨ts, _, rfl⟩ := Option.map_eq_some_iff.mp he
  rfl

theorem exit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, isPoint k = false := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  rfl

theorem launch (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Log q m (startMembers m s o site cells r i entries).1
  | [], _, _ => refl
  | (entry, given) :: rest, m, i => by
    rw [startMembers_cons]
    refine Log.trans ?_ (launch s o site cells r rest _ (i + 1))
    unfold startNext
    refine Log.trans (u := startBase m s o site cells r i entry given) ?_ (emit s _ fun _ k hk => ?_)
    · exact born rfl rfl rfl rfl (.of fun _ _ _ _ e => by cases e)
    · rcases List.mem_cons.mp hk with rfl | later
      · rfl
      · exact args _ _ k later

theorem inOrder (o : StrandId) (site : Nat) : ∀ (entries : List (P × List (String × Held))) (m : Machine P)
    (i : Nat), Log q m (inOrderMembers m o site i entries).1
  | [], _, _ => refl
  | (entry, given) :: rest, m, i => by
    rw [inOrderMembers_cons]
    exact Log.trans (u := inOrderNext m o site i given) (same rfl rfl rfl rfl) (inOrder o site rest _ (i + 1))

end Log

/-! ## A row's claims -/

/-- A claim of a row is a write. -/
theorem claim_writes {r : StrandReach} {row : Row P} {s t : Store} {acc evs : List RowEvent}
    {ctl : Control P} (run : execRow r row s acc = .ok t evs ctl)
    (h : ∀ a ∈ RowEvent.accesses acc, a.claim = true → a.writes = true) :
    ∀ a ∈ RowEvent.accesses evs, a.claim = true → a.writes = true := by
  have more : ∀ {acc new : List RowEvent}, (∀ a ∈ RowEvent.accesses acc, a.claim = true → a.writes = true) →
      (∀ a ∈ RowEvent.accesses new, a.claim = true → a.writes = true) →
      ∀ a ∈ RowEvent.accesses (acc ++ new), a.claim = true → a.writes = true := by
    intro acc new h1 h2 a ha
    unfold RowEvent.accesses at h1 h2 ha
    rw [List.filterMap_append] at ha
    rcases List.mem_append.mp ha with old | late
    · exact h1 a old
    · exact h2 a late
  have single : ∀ {x : Access} {v : Option Held}, (x.claim = true → x.writes = true) →
      ∀ a ∈ RowEvent.accesses [.access x v], a.claim = true → a.writes = true := by
    intro x v hx a ha
    cases List.mem_singleton.mp ha
    exact hx
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at run
    split at run
    · exact ih _ run (more h (single fun c => by cases c))
    · cases run
  | consume p k mark ih =>
    simp only [execRow] at run
    split at run
    · exact ih _ run (more h (single fun _ => rfl))
    · cases run
  | write p v next ih =>
    simp only [execRow] at run
    split at run
    · refine ih run (more h ?_)
      intro a ha
      unfold RowEvent.ofWrite at ha
      split at ha <;>
      · cases List.mem_singleton.mp ha
        exact fun _ => rfl
    · cases run
  | claim p update k ih =>
    simp only [execRow] at run
    split at run
    · split at run
      · exact ih _ run (more h (single fun _ => rfl))
      · split at run
        · exact ih _ run (more h (single fun _ => rfl))
        · cases run
    · cases run
  | outside => cases run
  | finish =>
    simp only [execRow, RowResult.ok.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact h

/-- The claims a list of accesses counts. -/
theorem noted : ∀ (accs : List Access) (m : Machine P), (m.noteClaims accs).trace = m.trace ∧
    (m.noteClaims accs).record = m.record ∧ (m.noteClaims accs).strands = m.strands ∧
    ∀ w ob, m.obj? w = some ob → ∃ ob', (m.noteClaims accs).obj? w = some ob' ∧
      (ob'.claims = ob.claims ∨ ∃ a ∈ accs, a.claim = true ∧ a.place.root = .word w)
  | [], m => ⟨rfl, rfl, rfl, fun _ ob look => ⟨ob, look, .inl rfl⟩⟩
  | x :: xs, m => by
    rw [FrameStep.noteClaims_cons]
    obtain ⟨_, hst, ht, _, _, hr, _, hobj⟩ := FrameStep.noteOne m x
    obtain ⟨t, r, st, count⟩ := noted xs (m.noteClaims [x])
    refine ⟨t.trans ht, r.trans hr, st.trans hst, fun w ob look => ?_⟩
    have first : ∃ ob₁, (m.noteClaims [x]).obj? w = some ob₁ ∧
        (ob₁.claims = ob.claims ∨ (x.claim = true ∧ x.place.root = .word w)) := by
      by_cases same : (m.noteClaims [x]).obj? w = m.obj? w
      · exact ⟨ob, same.trans look, .inl rfl⟩
      · have root := hobj w same
        cases hc : x.claim with
        | false => exact absurd (by simp [Machine.noteClaims, hc]) same
        | true =>
          have e : m.noteClaims [x] = m.setObj w { ob with claims := ob.claims + 1 } := by
            simp [Machine.noteClaims, hc, root, look]
          exact ⟨_, by rw [e, ChildWalk.obj?_setObj_self, look]; rfl, .inr ⟨rfl, root⟩⟩
    obtain ⟨ob₁, look₁, one⟩ := first
    obtain ⟨ob₂, look₂, rest⟩ := count w ob₁ look₁
    refine ⟨ob₂, look₂, ?_⟩
    rcases one with e₁ | ⟨cl, root⟩
    · rcases rest with e₂ | ⟨a, ha, cl, root⟩
      · exact .inl (e₂.trans e₁)
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, cl, root⟩
    · exact .inr ⟨x, List.mem_cons_self, cl, root⟩

/-- The accesses of a row and the claims it counts. -/
theorem rowLog {q : Bool} {m : Machine P} {r : StrandReach} {row : Row P} {t : Store} {evs : List RowEvent}
    {ctl : Control P} (y : StrandId) (run : execRow r row m.store [] = .ok t evs ctl) :
    Log q m (ReplaySteps.rowMachine m y t evs) := by
  unfold ReplaySteps.rowMachine
  obtain ⟨ht, hr, hst, count⟩ := noted (RowEvent.accesses evs)
    (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind))
  have base : Log q m (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind)) :=
    .stores t y _ fun k hk => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
      cases e <;> rfl
  refine ⟨hr.trans base.record, fun f => by rw [hst]; exact base.fine f, fun rec => ?_⟩
  refine ⟨evs.map RowEvent.toEvKind, ?_, fun _ k hk => ?_, fun w ob look => ?_⟩
  · unfold kinds
    rw [ht]
    exact Log.emit_kinds ({ m with store := t } : Machine P) y _ rec
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
    cases e <;> rfl
  · have look' : (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind)).obj? w = some ob := by
      unfold Machine.obj? at look ⊢
      rw [Log.emit_objects]
      exact look
    obtain ⟨ob', found, same | ⟨a, ha, cl, root⟩⟩ := count w ob look'
    · exact ⟨ob', found, .inl same⟩
    · refine ⟨ob', found, .inr ⟨a, ?_, claim_writes run (fun _ h => by cases h) a ha cl, root⟩⟩
      obtain ⟨e, he, hk⟩ := List.mem_filterMap.mp ha
      cases e with
      | access x v =>
        cases hk
        exact List.mem_map.mpr ⟨_, he, rfl⟩
      | refBind => cases hk

/-! ## A strand's step -/

theorem run_fine {x : Strand P} (h : x.mode = .run) : Fine x :=
  .of fun _ _ _ _ e => by rw [h] at e; cases e

theorem goto_fine {x : Strand P} (p : P) (h : x.mode = .run) : Fine (x.goto p) :=
  run_fine ((FrameReach.goto_fields x p).2.2.2.trans h)

section
variable {env : Env} {m n : Machine P} {st : Strand P} {e : List Effect}

/-- A control's step adds no effect of an atomic statement. -/
theorem controlLog {f : Frame P} {fs : List (Frame P)} {ctl : Control P} {accs : List Access}
    {eff : List Effect} (run : st.mode = .run) (frames : st.frames = f :: fs)
    (h : applyControl env m st f fs ctl accs eff = .next n e) : Log true m n := by
  cases ctl <;> simp only [applyControl] at h
  case goto next =>
    cases h
    exact .set (run_fine run)
  case call entry args dests resume =>
    cases h
    refine Log.put ?_ (by exact run_fine run)
    exact (Log.stores _ _ _ (Log.args _ _)).trans (.same rfl rfl rfl rfl)
  case ret results =>
    split at h
    · cases h
    split at h
    · cases h
      exact (Log.same (m := m) (n := { m with ended := some _ }) rfl rfl rfl rfl).trans (.one _ _ (by rfl))
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h
        · cases h
        · split at h
          · split at h
            · split at h
              · rename_i hw
                cases h
                exact (Log.write hw).trans (.set (run_fine run))
              · cases h
            · cases h
          · cases h
      · cases h
        refine Log.trans (u := m.lastReturn st.id f.act) ?_ (.set (run_fine run))
        rcases Machine.lastReturn_cases m st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
        · exact .refl
        · exact (Log.emit _ _ fun _ => Log.exit _ _).trans (.same rfl rfl rfl rfl)
    | cons g rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · rename_i hw
        cases h
        refine Log.put (Log.trans ?_ (.pairs hw)) (by exact run_fine run)
        exact (Log.emit _ _ fun _ => Log.exit _ _).trans (.same rfl rfl rfl rfl)
      · cases h
  case tail entry args rel =>
    split at h
    · cases h
    split at h
    · cases h
    cases h
    refine Log.put ?_ (by exact run_fine run)
    exact (Log.stores _ _ _ (Log.args _ _)).trans (.same rfl rfl rfl rfl)
  case start entry args dest next walk =>
    cases h
    refine Log.put (Log.trans ?_ (.emit _ _ fun _ k hk => ?_)) (by exact run_fine run)
    · exact .born rfl rfl rfl rfl (run_fine rfl)
    · rcases List.mem_cons.mp hk with rfl | later
      · rfl
      · exact Log.args _ _ k later
  case join next =>
    cases h
    exact .set (.of fun _ _ _ _ e => by cases e)
  case joinOne dest next =>
    split at h
    · cases h
      exact .set (.of fun _ _ _ _ e => by cases e)
    · cases h
  case overlap members cells next =>
    split at h
    · cases h
      exact Log.trans (Log.trans (Log.trans (.same (n := m.setCounts _ _) rfl rfl rfl rfl)
        (.launch _ _ _ _ _ _ _ _)) (.same (n := Machine.noteLaunch _ _ _ _) rfl rfl rfl rfl))
        (.set (.of fun _ _ _ _ e => by cases e))
    · cases h
      refine Log.trans (Log.trans (Log.trans (Log.trans (.same (n := m.setCounts _ _) rfl rfl rfl rfl)
        (.inOrder _ _ _ _ _)) (.emit _ _ fun _ k hk => ?_))
        (.same (n := Machine.noteLaunch _ _ _ _) rfl rfl rfl rfl)) (.set (run_fine run))
      obtain ⟨⟨g, _, given⟩, _, mem⟩ := List.mem_flatMap.mp hk
      exact Log.args _ _ k mem
  case create kind walk value dest next =>
    split at h
    · rename_i hc
      cases h
      refine Log.put ?_ (by exact run_fine run)
      exact (Log.create hc).trans (.same rfl rfl rfl rfl)
    · cases h
  case share o dest next =>
    split at h
    · rename_i hc
      cases h
      exact (Log.share hc).trans (.set (run_fine run))
    · cases h
  case close handle dest next =>
    split at h
    · rename_i hc
      cases h
      exact (Log.close hc).trans (.set (run_fine run))
    · cases h
  case scopeExit ends rel next =>
    split at h
    · cases h
      refine Log.trans ?_ (.set (run_fine run))
      split
      · exact .refl
      · exact .one _ _ rfl
    · cases h
  case atomicBegin target header next =>
    split at h
    · cases h
    · split at h
      · rename_i hb
        cases h
        refine (Log.begin hb).trans (.set ?_)
        intro o a seen next' eq
        cases eq
        exact ⟨by rw [frames]; simp, Nat.zero_le _, fun i _ lt => absurd lt (Nat.not_lt_zero i)⟩
      · cases h
  case atomicEnd next =>
    split at h
    · rename_i hc
      cases h
      exact (Log.complete hc).trans (.set (run_fine run))
    · cases h
  case host fn args waits dest writes next =>
    split at h
    · split at h
      · cases h
      · cases h
        exact Log.trans (Log.trans (.same (n := m.setCounts _ _) rfl rfl rfl rfl) (.one _ _ rfl))
          (.set (.of fun _ _ _ _ e => by cases e))
    · split at h
      · cases h
      · rename_i hp
        split at h
        · rename_i hw
          cases h
          refine Log.put (Log.trans (Log.trans ?_ (.pairs hp)) (.write hw)) (by exact run_fine run)
          exact (Log.same (m := m) (n := m.setCounts _ _) rfl rfl rfl rfl).trans (.one _ _ (by rfl))
        · cases h
  case input dest next =>
    split at h
    · rename_i hw
      cases h
      refine Log.put ?_ (by exact run_fine run)
      exact (Log.write hw).trans (.same rfl rfl rfl rfl)
    · cases h
  case endExecution fn args status =>
    split at h
    · cases h
    · cases h
      refine Log.trans (Log.trans (.same (n := { m with ended := some status }) rfl rfl rfl rfl)
        (.emit _ _ fun _ k hk => ?_)) (.same rfl rfl rfl rfl)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl

theorem pendingLog {p : Pending} (fs : Fine st) (h : pendingStep m st p = .next n e) : Log true m n := by
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact (Log.release hr).trans (.set fs)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i hr
      cases h
      exact (Log.life hr).trans (.set fs)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      refine Log.put ?_ (by exact fs)
      exact (Log.emit _ _ fun _ => Log.exit _ _).trans (.same rfl rfl rfl rfl)

/-- A strand's step adds no effect of an atomic statement, or is the point of
one: its guard was true on the store and on the values read, every word of it
read. -/
theorem strandLog [Code C P] {c : C} {s : StrandId} (fine : ∀ y ∈ m.strands, Fine y)
    (h : stepStrand c env m s = .next n e) :
    Log true m n ∨ (Log false m n ∧ ∃ x o a seen next reads, m.strand? s = some x ∧
      x.mode = .atomic o a seen next ∧ seen.length = a.words.length ∧
      evalTest [o] (a.test (seen.map (·.1))) m.store [] = .ok (true, reads) ∧
      (m.record = true → kinds n = kinds m ++ (.atomicEffect o :: reads.map .access))) := by
  obtain ⟨hend, ⟨x, look, live⟩, room⟩ := stepStrand_next_shape h
  have fx : Fine x := fine x (List.mem_of_find?_eq_some look)
  simp only [stepStrand, hend, look, live, room, Bool.false_eq_true, ↓reduceIte] at h
  cases hp : x.pending with
  | cons p ps =>
    rw [hp] at h
    dsimp only at h
    exact .inl (pendingLog (by exact fx) h)
  | nil =>
    rw [hp] at h
    cases hm : x.mode with
    | run =>
      rw [hm] at h
      dsimp only at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i f fs frames
        split at h
        · cases h
        · rename_i t evs ctl run
          exact .inl ((rowLog x.id run).trans (controlLog (by first | exact hm | rfl) (by exact frames) h))
    | joining ids cells next =>
      rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hr
          split at h
          · rename_i hj
            cases h
            refine .inl (Log.put ?_ (by exact goto_fine next rfl))
            refine Log.trans (((Log.emit _ _ fun _ k hk => ?_).trans (.reduceAll hr)).trans (.results hj)) ?_
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
              rfl
            · refine (Log.emit _ _ fun _ k hk => ?_).trans (.same rfl rfl rfl rfl)
              obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp hk
              exact Log.exit _ _ k mem
          · cases h
        · cases h
    | host k dest writes next produced =>
      rw [hm] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i hw
          cases h
          exact .inl (((Log.one _ _ rfl).trans (.write hw)).trans (.set (goto_fine next (by rfl))))
        · cases h
    | atomic o a seen next =>
      rw [hm] at h
      dsimp only at h
      obtain ⟨some', le, words⟩ := fx o a seen next hm
      simp only [atomicStep] at h
      split at h
      · rename_i p hw
        split at h
        · rename_i w v root _ _
          cases h
          refine .inl ((Log.one _ _ rfl).trans (.set ?_))
          intro o' a' seen' next' eq
          cases eq
          refine ⟨some', ?_, fun i p' lt hi => ?_⟩
          · rw [List.length_append]
            exact (List.getElem?_eq_some_iff.mp hw).1
          · rw [List.length_append] at lt
            by_cases old : i < seen.length
            · exact words i p' old hi
            · have e : i = seen.length := by
                simp only [List.length_cons, List.length_nil] at lt
                omega
              subst e
              cases hw.symm.trans hi
              exact ⟨w, root⟩
        · cases h
      · rename_i none'
        have all : seen.length = a.words.length :=
          Nat.le_antisymm le (List.getElem?_eq_none_iff.mp none')
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i reads ok
            cases h
            refine .inr ⟨(Log.emit _ _ fun no => by cases no).trans (.set (goto_fine next (by rfl))),
              x, o, a, seen, next, reads, look, hm, all, ok, fun rec => ?_⟩
            exact Log.emit_kinds m x.id _ rec
          · split at h
            · cases h
              refine .inl (.set ?_)
              intro o' a' seen' next' eq
              cases eq
              exact ⟨some', Nat.zero_le _, fun i _ lt => absurd lt (Nat.not_lt_zero i)⟩
            · cases h

end

section
variable [Code C P] {c : C} {env : Env} {m n : Machine P}

theorem Log.commits {q : Bool} (es : List Effect) : Log q n (commit n es) := .same rfl rfl rfl rfl

theorem Log.any {q : Bool} (h : Log q m n) : Log false m n :=
  ⟨h.record, h.fine, fun rec => by
    obtain ⟨ks, e, _, count⟩ := h.log rec
    exact ⟨ks, e, fun no => (by cases no), count⟩⟩

/-- A step of any source counts claims by what it records, and keeps each
record `Fine`. -/
theorem sourceLog (fine : ∀ y ∈ m.strands, Fine y) {src : StepSource} (step : stepAt c env m src = some n) :
    Log false m n := by
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨n', e, raw⟩ := stepBy_next step
    rw [ReplaySteps.commitOf step raw]
    refine Log.trans ?_ (.commits e)
    rcases strandLog fine raw with all | ⟨all, _⟩
    · exact all.any
    · exact all
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    rename_i b made
    cases step
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      have base : Log false m u := (Log.one _ _ rfl).trans (.pairs hpairs)
      refine Log.trans (Log.trans ?_ (.set (.of fun _ _ _ _ e => by cases e))) (.commits _)
      refine ⟨base.record, base.fine, fun rec => ?_⟩
      obtain ⟨ks, e, no, count⟩ := base.log rec
      refine ⟨ks, ?_, no, count⟩
      rw [← e]
      unfold kinds Machine.markHost
      simp only [Array.toList_append, Array.toList_map, List.map_append, List.map_map]
      show List.map (fun e : Event => e.kind) _ ++ List.map (fun e : Event => e.kind) _ = _
      rw [← List.map_append, ← Array.toList_append, Array.extract_append_extract]
      simp
      exact List.take_of_length_le (by
        rw [List.length_map, Array.length_toList]
        exact Nat.le_max_right _ _)
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    rename_i status _ _
    refine Log.trans (n := commit _ _) ?_ (.commits _)
    refine ⟨rfl, fun f => f, fun rec => ⟨[.hostTermination status], ?_, fun no => (by cases no),
      fun w ob look => ⟨ob, look, .inl rfl⟩⟩⟩
    unfold kinds
    simp [rec]

theorem fine_start : ∀ y ∈ (Machine.start c : Machine P).strands, Fine y := by
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact run_fine rfl

theorem fine_reaches (reach : Reaches c env (Machine.start c) m) : ∀ y ∈ m.strands, Fine y := by
  suffices ∀ {a b : Machine P}, Reaches c env a b → (∀ y ∈ a.strands, Fine y) → ∀ y ∈ b.strands, Fine y from
    this reach fine_start
  intro a b path
  induction path with
  | refl => exact fun h => h
  | step _ _ _ _ step _ ih => exact fun h => ih ((sourceLog h step).fine h)

theorem step_kinds {ks : List EvKind} (e : kinds n = kinds m ++ ks) :
    (stepEvents m n).map (·.kind) = ks := by
  unfold stepEvents
  rw [List.map_drop]
  show (kinds n).drop _ = _
  rw [e, List.drop_append_of_le_length (by unfold kinds; simp)]
  have : (kinds m).drop m.trace.size = [] := List.drop_eq_nil_of_le (by unfold kinds; simp)
  rw [this, List.nil_append]

/-! ## A test on another store -/

/-- A test whose reads give the values they gave gives what it gave. -/
theorem evalTest_same {hs : List ObjId} {s t : Store}
    (roots : ∀ r, (t.root? r).isSome = true → t.rootExists r = true) {b : Bool} {reads : List Access} :
    ∀ {T : Test} {acc : List Access}, evalTest hs T s acc = .ok (b, reads) →
      (∀ r ∈ reads, ∀ h, s.get? r.place = some h → t.get? r.place = some h) →
      (∀ a ∈ acc, a ∈ reads) ∧ evalTest hs T t acc = .ok (b, reads) := by
  intro T
  induction T with
  | read p k ih =>
    intro acc run same
    simp only [evalTest] at run ⊢
    split at run
    · cases run
    · rename_i h dfd get noWord
      obtain ⟨mem, more⟩ := ih h run same
      have here : t.get? p = some h :=
        same { kind := .read, place := p } (mem _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) h get
      have exist : t.placeExists p = true := by
        cases h with
        | owned v => exact (rel_placeExists_of_get roots here).1
        | _ =>
          obtain ⟨r, path⟩ := p
          cases path with
          | nil =>
            have e : t.root? r = some _ := here
            have whole := roots r (by rw [e]; rfl)
            simp [Store.placeExists, whole]
          | cons i path =>
            unfold Store.get? at here
            dsimp only at here
            split at here
            · rename_i e
              cases e
            · obtain ⟨_, _, no⟩ := Option.map_eq_some_iff.mp here
              cases no
            · cases here
      have dfd' : ({ kind := .read, place := p } : Access).defined t hs = true := by
        unfold Access.defined at dfd ⊢
        simp only [Bool.and_eq_true] at dfd ⊢
        refine ⟨⟨exist, ?_⟩, dfd.2⟩
        simp [Store.holds, here]
      refine ⟨fun a ha => mem a (List.mem_append_left _ ha), ?_⟩
      rw [dfd', here]
      cases root : p.root with
      | word w => exact absurd root (noWord w)
      | _ => exact more
    · cases run
  | result v =>
    intro acc run _
    simp only [evalTest, Except.ok.injEq, Prod.mk.injEq] at run ⊢
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨fun _ h => h, rfl, rfl⟩
  | outside why =>
    intro acc run
    cases run

end

end Guards

open Guards in
/-- [SHARE-3]: a statement takes effect at a step at which its guard is true. -/
theorem guardHoldsAtEffect : GuardHoldsAtEffect := by
  intro C P _ c env m m' s o reach step mem
  have recorded : m.record = true := (FrameReach.struct_reaches reach).inv.record
  obtain ⟨n, e, raw⟩ := stepBy_next step
  have kind : EvKind.atomicEffect o ∈ (stepEvents m n).map (·.kind) := by
    rw [ReplaySteps.commitOf step raw] at mem
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  rcases strandLog (fine_reaches reach) raw with all | ⟨_, x, o', a, seen, next, reads, look, mode, len, ok, added⟩
  · obtain ⟨ks, eq, no, _⟩ := all.log recorded
    rw [step_kinds eq] at kind
    exact absurd (no rfl _ kind) (by simp [isPoint])
  · rw [step_kinds (added recorded)] at kind
    rcases List.mem_cons.mp kind with same | read
    · cases same
      exact ⟨x, a, seen, next, reads, look, mode, len, ok⟩
    · obtain ⟨_, _, no⟩ := List.mem_map.mp read
      cases no

open Guards in
/-- [SHARE-3]: a waiting strand keeps waiting across a step of another source
that writes no place its guard's test reads and no part of a one-word cell its
guard read. -/
theorem guardChangesOnlyByWrites : GuardChangesOnlyByWrites := by
  intro C P _ c env m m' s t o st h seen next reads noEx reach stay ne look mode len fresh test waits step open' quiet
  have w := FrameReach.struct_reaches reach
  have w' := FrameReach.struct_reaches (reach.tail step)
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some look
  obtain ⟨some', _, words⟩ := fine_reaches reach st mem o h seen next mode
  -- The strand's own state.
  have apart : s ≠ t.concerns := by
    cases t with
    | strand u => exact fun e => ne (by rw [e]; rfl)
    | host u =>
      intro e
      change s = u at e
      subst e
      simp only [stepAt] at step
      split at step
      · simp [produceStep, look, mode] at step
      · cases step
    | terminate =>
      simp only [stepAt] at step
      split at step
      · unfold terminateStep at step
        split at step <;> try contradiction
        split at step <;> try contradiction
        cases step
        cases open'
      · cases step
  have look' : m'.strand? s = some st := by
    by_cases same : m'.strand? s = m.strand? s
    · exact same.trans look
    · have gone := ((frameRecords C P c env m m' t reach step).1 s apart same).1
      rw [look] at gone
      cases gone
  have room : ∀ u : Machine P, u.exhausted env = false := by
    intro u
    unfold Machine.exhausted
    rw [List.any_eq_false]
    intro x _
    simp [noEx x.id x.steps]
  have hend : m.ended = none := by
    cases e : m.ended with
    | none => rfl
    | some v => simp [stepStrand, e] at waits
  have live : st.completed = false := by
    cases e : st.completed with
    | false => rfl
    | true => simp [stepStrand, hend, look, e] at waits
  have idle : st.pending = [] := by
    cases e : st.pending with
    | nil => rfl
    | cons p ps =>
      simp only [stepStrand, hend, look, live, room m, e, Bool.false_eq_true, ↓reduceIte] at waits
      cases p <;> simp only [pendingStep] at waits <;> split at waits <;> cases waits
  have at' : ∀ u : Machine P, u.ended = none → u.strand? s = some st →
      stepStrand c env u s = atomicStep u { st with steps := st.steps + 1 } o h seen next := by
    intro u hu lu
    simp only [stepStrand, hu, lu, live, room u, idle, mode, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨f, fs, frames⟩ := List.exists_cons_of_ne_nil some'
  -- The test reads what it read.
  have local' : ∀ r ∈ reads, LocalTo [m.store] f.act st.redirect r.place := by
    intro r hr
    have := (stay.2.2.2 m st f fs o h seen next false reads ⟨reach, .refl _⟩ mem mode frames len test).2 r hr
    rwa [FrameReach.Ready.redirected] at this
  have same : ∀ r ∈ reads, ∀ v, m.store.get? r.place = some v → m'.store.get? r.place = some v := by
    intro r hr v got
    by_cases e : m'.store.get? r.place = m.store.get? r.place
    · exact e.trans got
    · exfalso
      rcases frameWrites C P c env m m' t r.place reach step e with ⟨ev, hev, a, kind, wr, over⟩ | ⟨act, name, root, diff⟩
      · rw [(quiet ev hev a kind wr).1 r hr] at over
        cases over
      · have held : (m.store.root? (.binding act name)).isSome = true := by
          rw [← root]
          cases hr : m.store.root? r.place.root with
          | some _ => rfl
          | none =>
            rw [FrameStep.get?_of_root?_none hr] at got
            cases got
        have alive := w.inv.bound act name held
        exact diff ⟨fun _ => FrameReach.kept stay reach step look look' frames idle (local' r hr) root alive,
          fun _ => alive⟩
  have roots : ∀ r, (m'.store.root? r).isSome = true → m'.store.rootExists r = true := by
    intro r hr
    cases r with
    | binding act name => exact List.contains_iff_mem.mpr (w'.inv.bound act name hr)
    | _ => rfl
  have test' : evalTest [o] (h.test (seen.map (·.1))) m'.store [] = .ok (false, reads) :=
    (evalTest_same roots test same).2
  -- No word it read has been claimed.
  have counted : ∀ p v k, (p, (v, k)) ∈ h.words.zip seen →
      ∃ i ob, p.root = .word i ∧ m'.obj? i = some ob ∧ ob.claims = k := by
    intro p v k hz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨hp, hs⟩ := List.getElem?_zip_eq_some.mp hi
    have lt : i < seen.length := (List.getElem?_eq_some_iff.mp hs).1
    obtain ⟨x, root⟩ := words i p lt hp
    obtain ⟨ob, found, claims⟩ := fresh i p x v k hp root hs
    obtain ⟨ks, eq, _, count⟩ := (sourceLog (fine_reaches reach) step).log w.inv.record
    obtain ⟨ob', found', eq' | ⟨a, ha, wr, hit⟩⟩ := count x ob found
    · exact ⟨x, ob', root, found', eq'.trans claims⟩
    · rw [← step_kinds eq] at ha
      obtain ⟨ev, hev, kind⟩ := List.mem_map.mp ha
      exact absurd (hit.trans root.symm) ((quiet ev hev a kind wr).2 p (List.mem_of_getElem? hp))
  rw [at' m' open' look']
  simp only [atomicStep]
  rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_eq len.symm)]
  dsimp only
  split
  · rfl
  · rw [test']
    dsimp only
    rw [ite_eq_right]
    intro claimed
    obtain ⟨⟨p, v, k⟩, hz, bad⟩ := List.any_eq_true.mp claimed
    obtain ⟨i, ob, root, found, eq⟩ := counted p v k hz
    simp [root, found, eq] at bad

end Kernel
