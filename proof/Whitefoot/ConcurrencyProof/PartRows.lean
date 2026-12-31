module

public import Whitefoot.ConcurrencyProof.PartRuns
public import Whitefoot.ConcurrencyProof.HeldValues
public import Whitefoot.ConcurrencyProof.MemberRowRun
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.StateProof.Basics

/-! # Rows that operate on positions

The mask includes dependent temporaries. A private sparse copy can hide its
entire root even though only one payload is updated. The operand's row may
write a sibling of that payload in an ordinary aggregate.
-/

@[expose] public section


namespace Kernel.Varied
open Operand

variable {P I : Type} {r : StrandReach} {W : Place → Prop} {p q : Place}
  {s t : Store} {row : Row P} {evs : List RowEvent} {ctl : Control P}

/-- A separate row preserves existence, contents and the entry selector. -/
theorem row_preserves (run : execRow r row s [] = .ok t evs ctl)
    (apart : ∀ a ∈ RowEvent.accesses evs, a.place.overlaps p = false) :
    StorePut.Agrees s t p := by
  refine execRow_induction _ _ _ _ _ _ run (fun u _ => StorePut.Agrees s u p)
    (.refl _ _) ?_
  intro instr u acc a added next v _ step tail ih
  rcases step.storeEffect with ⟨rfl, _⟩ | ⟨_, put, _⟩
  · exact ih
  · exact ih.compose (.apart put (apart a (ReplayRows.mem_of_run tail
      (by rw [step.one_access]; exact List.mem_singleton_self _))))

def PartStores (W : Place → Prop) (b : I) (stores : I → Store) : Prop :=
  ∀ i, Outside W (stores b) (stores i)

variable {b : I} {stores after : I → Store}

/-- Only the real execution supplies the operand and its accesses. -/
theorem PartStores.quiet (h : PartStores W b stores)
    (run : execRow r row (stores b) [] = .ok t evs ctl)
    (free : ∀ a ∈ RowEvent.accesses evs, Separate W a.place) :
    ∃ out : I → Store, (∀ i, execRow r row (stores i) [] = .ok (out i) evs ctl) ∧
      PartStores W b out ∧ ∀ i x, W x → StorePut.Agrees (stores i) (out i) x := by
  have each (i : I) := MemberRowRun.rowRuns row run (a := stores i)
    (fun a ha => (h i).symm _ (free a ha))
  obtain ⟨out, both⟩ := Classical.axiomOfChoice each
  have runs (i : I) := (both i).1
  have eq : out b = t := (RowResult.ok.inj ((runs b).symm.trans run)).1
  refine ⟨out, runs, fun i => ?_, fun i x hx => row_preserves (runs i) ?_⟩
  · rw [eq]
    exact Outside.symm (fun z hz => (both i).2.entry z ((h i).symm z hz))
  · intro a ha
    rw [Place.overlaps, Bool.or_comm]
    exact free a ha x hx

/-- Writability is local to the actual place, including the key packing
condition when a place denotes an entry. -/
def Writable (r : StrandReach) (s : Store) (p : Place) (v : Owned) : Prop :=
  ({ kind := .write, place := p } : Access).defined s r.writeHolding = true ∧
  s.takesAt p v = true

theorem Writable.put {v : Owned} (h : Writable r s p v) :
    ∃ t, s.put p (some (.owned v)) = some t :=
  StorePut.putDefined (x := some v) (ReplayRows.defined_exists h.1)
    (by intro u e; cases e; exact h.2)

theorem Writable.kept {v : Owned} (h : Writable r s p v) (same : StorePut.Agrees s t p) :
    Writable r t p v := by
  simpa only [Writable, Access.defined, Store.takesAt, ← same.1.1, ← same.2, BEq.rfl, Bool.true_or] using h

def accessAt (k : AccessKind) (p : Place) : RowEvent := .access { kind := k, place := p } none

theorem write_part {v : Owned} {x : Place} (hit : x.redirectBy r.redirect = p)
    (can : Writable r s p v) (put : s.put p (some (.owned v)) = some t)
    (next : Row P) (acc : List RowEvent) :
    execRow r (.write x (.owned v) next) s acc =
      execRow r next t (acc ++ [accessAt .write p]) := by
  simp only [execRow, hit, can.1, put]
  have log : RowEvent.ofWrite {kind := .write, place := p} p (.owned v) =
      [accessAt .write p] := by
    unfold RowEvent.ofWrite
    cases p.path <;> rfl
  rw [log]

theorem read_part {v : Owned} {x : Place} (hit : x.redirectBy r.redirect = p)
    (live : ({kind := .read, place := p} : Access).defined s r.holding = true)
    (get : s.get? p = some (.owned v)) (k : Held → Row P) (acc : List RowEvent) :
    execRow r (.read x k) s acc = execRow r (k (.owned v)) s (acc ++ [accessAt .read p]) := by
  simp only [execRow, hit, live, get, accessAt]

theorem PartStores.store {v : I → Owned} (h : PartStores W b stores) (masked : W p)
    (can : ∀ i, Writable r (stores i) p (v i)) :
    ∃ out : I → Store, (∀ i, (stores i).put p (some (.owned (v i))) = some (out i)) ∧
      PartStores W b out ∧ (∀ i, (out i).get? p = some (.owned (v i))) ∧
      ∀ z, p.overlaps z = false → ∀ i, StorePut.Agrees (stores i) (out i) z := by
  obtain ⟨out, put⟩ := Classical.axiomOfChoice (fun i => (can i).put)
  exact ⟨out, put, fun i => (h i).varied masked (put b) (put i),
    fun i => StateProof.get?_put_self (put i), fun _ hz i => .apart (put i) hz⟩

/-- Write the result of an earlier computation. A merely typed temporary
cannot supply this evidence. -/
theorem PartStores.result {T : Owned → Prop} {op : Owned → Owned → Owned} {e : Owned}
    {v : I → Owned} {x : Place} (h : PartStores W b stores) (masked : W p)
    (hit : x.redirectBy r.redirect = p)
    (kept : Keeps.Holds op T .result (fun i => (stores i).get? p) (fun i => some (.owned (v i))))
    (can : ∀ i, Writable r (stores i) p (v i)) (C : Control P) :
    ∃ out : I → Store,
      (∀ i, execRow r (.write x (.owned (v i)) (.finish C)) (stores i) [] =
        .ok (out i) [accessAt .write p] C) ∧ PartStores W b out ∧
      Change T (.op e op) (fun i => (stores i).get? p) (fun i => (out i).get? p) ∧
      ∀ z, p.overlaps z = false → ∀ i, StorePut.Agrees (stores i) (out i) z := by
  obtain ⟨out, put, agree, get, rest⟩ := h.store masked can
  obtain ⟨d, td, done⟩ := kept
  refine ⟨out, fun i => ?_, agree, .add d td (fun i => ?_), rest⟩
  · rw [write_part hit (can i) (put i)]
    rfl
  · obtain ⟨u, _, old, value⟩ := done i
    exact ⟨u, old, (get i).trans value⟩

theorem PartStores.mark {T : Owned → Prop} {v : Owned} {x : Place}
    (h : PartStores W b stores) (masked : W p) (hit : x.redirectBy r.redirect = p)
    (can : ∀ i, Writable r (stores i) p v) (C : Control P) :
    ∃ out : I → Store,
      (∀ i, execRow r (.write x (.owned v) (.finish C)) (stores i) [] =
        .ok (out i) [accessAt .write p] C) ∧ PartStores W b out ∧
      Change T (.mark v) (fun i => (stores i).get? p) (fun i => (out i).get? p) ∧
      ∀ z, p.overlaps z = false → ∀ i, StorePut.Agrees (stores i) (out i) z := by
  obtain ⟨out, put, agree, get, rest⟩ := h.store (v := fun _ => v) masked can
  refine ⟨out, fun i => ?_, agree, ?_, rest⟩
  · rw [write_part hit (can i) (put i)]
    rfl
  · rw [show (fun i => (out i).get? p) = (fun _ => some (.owned v)) from funext get]
    exact .mark


def operandEvents (left : Bool) (p : Place) (es : List RowEvent) :=
  if left then accessAt .read p :: es else es ++ [accessAt .read p]

/-- Both orders of evaluation reach the same continuation, with its own
result in each run. Writes of the operand cannot change an old value. -/
theorem PartStores.operation {T : Owned → Prop} {op : Owned → Owned → Owned}
    {eval : List Owned → Except String Owned} {left : Bool} {u : I → Owned}
    {E : Row Held} {x : Place} {d : Owned}
    (h : PartStores W b stores) (masked : W p) (hit : x.redirectBy r.redirect = p)
    (live : ∀ i, ({kind := .read, place := p} : Access).defined (stores i) r.holding = true)
    (old : ∀ i, (stores i).get? p = some (.owned (u i))) (typed : ∀ i, T (u i))
    (rule : Combines left eval op T) (td : T d)
    (operand : execRow r E (stores b) [] = .ok t evs (.goto (.owned d)))
    (free : ∀ a ∈ RowEvent.accesses evs, Separate W a.place) :
    ∃ mid : I → Store, PartStores W b mid ∧
      (∀ i z, W z → StorePut.Agrees (stores i) (mid i) z) ∧
      Keeps.Holds op T .result (fun i => (mid i).get? p) (fun i => some (.owned (op (u i) d))) ∧
      ∀ i (k : Held → Row P), execRow r (accRow left eval x E k) (stores i) [] =
        execRow r (k (.owned (op (u i) d))) (mid i) (operandEvents left p evs) := by
  obtain ⟨mid, rows, agree, keep⟩ := h.quiet operand free
  have get (i : I) : (mid i).get? p = some (.owned (u i)) :=
    ((keep i p masked).1.2 p (ov_covers_refl p)).symm.trans (old i)
  refine ⟨mid, agree, keep, ⟨d, td, fun i => ⟨u i, typed i, get i, rfl⟩⟩, ?_⟩
  intro i k
  have got := rule.value _ _ (typed i) td
  have live' : ({kind := .read, place := p} : Access).defined (mid i) r.holding = true := by
    have ok := live i
    simpa only [Access.defined, Store.holds, (keep i p masked).1.1, old i, get i] using ok
  cases left
  · simp only [accRow, Bool.false_eq_true, ↓reduceIte, execRow_graft (rows i)]
    rw [read_part hit live' (get i), operated_run got]
    rfl
  · obtain ⟨more, eq, all⟩ := execRow_after E (rows i)
    simp only [List.nil_append] at eq
    subst more
    simp only [accRow, ↓reduceIte]
    rw [read_part hit (live i) (old i), execRow_graft (all _), operated_run got]
    rfl

/-- The assignment reads the old value again before displacing it. The
temporary is masked too, and after the write it only has a type guarantee. -/
theorem PartStores.displaced {T : Owned → Prop} {op : Owned → Owned → Owned} {e : Owned}
    {hold : Held → Held} {x o : Place} {u v : I → Owned}
    (h : PartStores W b stores) (masked : W p) (temp : W q) (sep : q.overlaps p = false)
    (hit : x.redirectBy r.redirect = p) (slot : o.redirectBy r.redirect = q)
    (owned : ∀ w, hold (.owned w) = .owned w)
    (live : ∀ i, ({kind := .read, place := p} : Access).defined (stores i) r.holding = true)
    (old : ∀ i, (stores i).get? p = some (.owned (u i))) (typed : ∀ i, T (u i))
    (kept : Keeps.Holds op T .result (fun i => (stores i).get? p) (fun i => some (.owned (v i))))
    (save : ∀ i, Writable r (stores i) q (u i)) (can : ∀ i, Writable r (stores i) p (v i))
    (C : Control P) (acc : List RowEvent) :
    ∃ out : I → Store,
      (∀ i, execRow r (displace hold x o C (.owned (v i))) (stores i) acc =
        .ok (out i) (((acc ++ [accessAt .read p]) ++ [accessAt .write q]) ++ [accessAt .write p]) C) ∧
      PartStores W b out ∧ Change T (.op e op) (fun i => (stores i).get? p) (fun i => (out i).get? p) ∧
      Keeps.Holds op T .varied (fun i => (out i).get? p) (fun i => (out i).get? q) ∧
      ∀ z, p.overlaps z = false → q.overlaps z = false → ∀ i, StorePut.Agrees (stores i) (out i) z := by
  obtain ⟨mid, put, rel, get, away⟩ := h.store temp save
  have can' (i : I) := (can i).kept (away p sep i)
  obtain ⟨out, last, agree, final, rest⟩ := rel.store masked can'
  obtain ⟨d, td, each⟩ := kept
  refine ⟨out, fun i => ?_, agree, .add d td (fun i => ?_), fun i => ?_,
    fun z hp hq i => (away z hq i).compose (rest z hp i)⟩
  · unfold displace
    rw [read_part hit (live i) (old i), owned, write_part slot (save i) (put i),
      write_part hit (can' i) (last i)]
    rfl
  · obtain ⟨w, _, start, value⟩ := each i
    exact ⟨w, start, (final i).trans value⟩
  · have back : p.overlaps q = false := by rw [Place.overlaps, Bool.or_comm]; exact sep
    exact ⟨u i, typed i, ((rest q back i).1.2 q (ov_covers_refl q)).symm.trans (get i)⟩


/-- The direct assignment is the result case with a displacement temporary.
Only the operand in the base store needs to be run by the caller. -/
theorem PartStores.accumulate {T : Owned → Prop} {op : Owned → Owned → Owned} {e : Owned}
    {eval : List Owned → Except String Owned} {left : Bool} {u : I → Owned}
    {E : Row Held} {x o : Place} {d : Owned} {hold : Held → Held}
    (h : PartStores W b stores) (masked : W p) (temp : W q) (sep : q.overlaps p = false)
    (hit : x.redirectBy r.redirect = p) (slot : o.redirectBy r.redirect = q)
    (owned : ∀ w, hold (.owned w) = .owned w)
    (live : ∀ i, ({kind := .read, place := p} : Access).defined (stores i) r.holding = true)
    (old : ∀ i, (stores i).get? p = some (.owned (u i))) (typed : ∀ i, T (u i))
    (rule : Combines left eval op T) (td : T d)
    (operand : execRow r E (stores b) [] = .ok t evs (.goto (.owned d)))
    (free : ∀ a ∈ RowEvent.accesses evs, Separate W a.place)
    (save : ∀ i, Writable r (stores i) q (u i))
    (can : ∀ i, Writable r (stores i) p (op (u i) d)) (C : Control P) :
    ∃ out : I → Store,
      (∀ i, execRow r (accRow left eval x E (displace hold x o C)) (stores i) [] =
        .ok (out i) (((operandEvents left p evs ++ [accessAt .read p]) ++ [accessAt .write q]) ++
          [accessAt .write p]) C) ∧
      PartStores W b out ∧ Change T (.op e op) (fun i => (stores i).get? p) (fun i => (out i).get? p) ∧
      Keeps.Holds op T .varied (fun i => (out i).get? p) (fun i => (out i).get? q) ∧
      ∀ z, W z → p.overlaps z = false → q.overlaps z = false →
        ∀ i, StorePut.Agrees (stores i) (out i) z := by
  obtain ⟨mid, rel, kept, result, prefixRun⟩ :=
    h.operation (P := P) masked hit live old typed rule td operand free
  have same (i : I) := kept i p masked
  have read (i : I) := (same i).1.2 p (ov_covers_refl p)
  have live' (i : I) : ({kind := .read, place := p} : Access).defined (mid i) r.holding = true := by
    simpa only [Access.defined, Store.holds, (same i).1.1, read i] using live i
  obtain ⟨out, runs, agree, change, varied, away⟩ := rel.displaced (e := e) masked temp sep hit slot
    owned live' (fun i => (read i).symm.trans (old i)) typed result
    (fun i => (save i).kept (kept i q temp)) (fun i => (can i).kept (same i)) C (operandEvents left p evs)
  refine ⟨out, fun i => (prefixRun i _).trans (runs i), agree, ?_, varied,
    fun z hz hp hq i => (kept i z hz).compose (away z hp hq i)⟩
  rw [show (fun i => (stores i).get? p) = (fun i => (mid i).get? p) from funext read]
  exact change

end Kernel.Varied
