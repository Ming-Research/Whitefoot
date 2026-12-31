module

public import Whitefoot.ConcurrencyProof.PartSteps

/-! # Supplying a row step to the comparison

A row changes at most one listed part. The other parts may share its
root. At control transfer their lookups must survive, but the temporary
mask may shrink when an activation returns.
-/

@[expose] public section

namespace Kernel.Varied
variable {P C I : Type} {b : I} {s t : I → Store} {W : Place → Prop}
  {r : StrandReach} {D : PartsAt} {row : Row P} {ctl : Control P} {events : List RowEvent}

structure LayoutAt (D : PartsAt) (W : Place → Prop) : Prop where
  masked : ∀ x, D.listed x → W (D.addr x)
  apart : ∀ x z, D.listed x → D.listed z → x ≠ z → (D.addr x).overlaps (D.addr z) = false

theorem LayoutAt.ordered (x : CellPart) (T : Owned → Prop) (masked : W x.cell) :
    LayoutAt (orderedAt x T) W :=
  ⟨by rintro _ rfl; exact masked, by rintro _ _ rfl rfl ne; exact absurd rfl ne⟩

theorem LayoutAt.copies (cells : List Cell) (y : StrandId) (T : CellPart → Owned → Prop)
    (masked : ∀ x : CellPart, x.In cells → W (x.copy (y, 0))) :
    LayoutAt (copiesAt cells y T) W :=
  ⟨masked, fun _ _ hx hz => copies_separate y hx hz⟩

structure RowChange (D : PartsAt) (W : Place → Prop) (b : I) (r : StrandReach)
    (row : Row P) (s t : I → Store) (events : List RowEvent) (ctl : Control P) : Prop where
  runs : ∀ i, execRow r row (s i) [] = .ok (t i) events ctl
  outside : PartStores W b t
  changes : ∀ z, D.listed z → Change (D.values z) z.family
    (fun i => (s i).get? (D.addr z)) (fun i => (t i).get? (D.addr z))

theorem RowChange.quiet {t' : Store} (layout : LayoutAt D W) (h : PartStores W b s)
    (run : execRow r row (s b) [] = .ok t' events ctl)
    (free : ∀ a ∈ RowEvent.accesses events, Separate W a.place) :
    ∃ out, RowChange D W b r row s out events ctl := by
  obtain ⟨out, runs, agree, kept⟩ := h.quiet run free
  refine ⟨out, runs, agree, fun z hz => ?_⟩
  have eq : (fun i => (s i).get? (D.addr z)) = (fun i => (out i).get? (D.addr z)) :=
    funext fun i => (kept i _ (layout.masked z hz)).1.2 _ (ov_covers_refl _)
  rw [eq]
  exact .same

theorem RowChange.one {x : CellPart} (layout : LayoutAt D W) (listed : D.listed x)
    (runs : ∀ i, execRow r row (s i) [] = .ok (t i) events ctl)
    (agree : PartStores W b t)
    (change : Change (D.values x) x.family (fun i => (s i).get? (D.addr x)) (fun i => (t i).get? (D.addr x)))
    (kept : ∀ z, D.listed z → (D.addr x).overlaps (D.addr z) = false →
      ∀ i, StorePut.Agrees (s i) (t i) (D.addr z)) :
    RowChange D W b r row s t events ctl := by
  refine ⟨runs, agree, fun z hz => ?_⟩
  by_cases eq : x = z
  · subst z; exact change
  have same : (fun i => (s i).get? (D.addr z)) = (fun i => (t i).get? (D.addr z)) :=
    funext fun i => (kept z hz (layout.apart x z listed hz eq) i).1.2 _ (ov_covers_refl _)
  rw [same]
  exact .same

theorem RowChange.mark {x : CellPart} {p : Place} {v : Owned}
    (layout : LayoutAt D W) (h : PartStores W b s) (listed : D.listed x) (fam : x.family = .mark v)
    (hit : p.redirectBy r.redirect = D.addr x) (can : ∀ i, Writable r (s i) (D.addr x) v)
    (ctl : Control P) :
    ∃ out, RowChange D W b r (.write p (.owned v) (.finish ctl)) s out [accessAt .write (D.addr x)] ctl := by
  obtain ⟨out, runs, agree, change, kept⟩ := h.mark (T := D.values x) (layout.masked x listed) hit can ctl
  exact ⟨out, .one layout listed runs agree (by rw [fam]; exact change) (fun z _ => kept (D.addr z))⟩

theorem RowChange.op {x : CellPart} {e d : Owned} {op : Owned → Owned → Owned} {p o q : Place}
    {eval : List Owned → Except String Owned} {left : Bool} {u : I → Owned}
    {E : Row Held} {hold : Held → Held} {mid : Store}
    (layout : LayoutAt D W) (h : PartStores W b s) (listed : D.listed x) (fam : x.family = .op e op)
    (temp : W q) (apart : ∀ z, D.listed z → q.overlaps (D.addr z) = false)
    (hit : p.redirectBy r.redirect = D.addr x) (slot : o.redirectBy r.redirect = q)
    (owned : ∀ w, hold (.owned w) = .owned w)
    (live : ∀ i, ({kind := .read, place := D.addr x} : Access).defined (s i) r.holding = true)
    (old : ∀ i, (s i).get? (D.addr x) = some (.owned (u i))) (typed : ∀ i, D.values x (u i))
    (rule : Combines left eval op (D.values x)) (td : D.values x d)
    (operand : execRow r E (s b) [] = .ok mid events (.goto (.owned d)))
    (free : ∀ a ∈ RowEvent.accesses events, Separate W a.place)
    (save : ∀ i, Writable r (s i) q (u i)) (can : ∀ i, Writable r (s i) (D.addr x) (op (u i) d))
    (ctl : Control P) :
    ∃ out es, RowChange D W b r (accRow left eval p E (displace hold p o ctl)) s out es ctl ∧
      Saved D x .varied q out := by
  obtain ⟨out, runs, agree, change, saved, kept⟩ := h.accumulate (e := e)
    (layout.masked x listed) temp (apart x listed) hit slot owned live old typed rule td operand free save can ctl
  exact ⟨out, _, .one layout listed runs agree (by rw [fam]; exact change)
    (fun z hz sep => kept _ (layout.masked z hz) sep (apart z hz)), listed, e, op, fam, saved⟩

/-- This is the step field of Comparison for a row. The caller checks
the postcondition of its own control invariant after the transfer. -/
theorem RowChange.step [Code C P] [RecordFree C P] {c : C} {env : Env} {y : StrandId}
    {m m' : Machine P} {k : I → Machine P} {es : List Effect}
    {st : Strand P} {f : Frame P} {fs : List (Frame P)} {out : I → Store}
    {R : Machine P → (I → Machine P) → Prop}
    (a : RowChange D W b st.reach (Code.rowAt c f.point f.act) (fun i => (k i).store) t events ctl)
    (common : ∀ i, k i = {m with store := (k i).store}) (base : k b = m)
    (raw : stepStrand c env m y = .next m' es) (bare : m.unrecorded = m)
    (running : m.ended = none) (found : m.strand? y = some st) (active : st.completed = false)
    (room : m.exhausted env = false) (pending : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: fs)
    (transfer : ∀ n : Machine P, PartSteps.Transfer env n {st with steps := st.steps + 1} f fs ctl
      (RowEvent.accesses events) (((RowEvent.accesses events).filter Access.shared).map fun _ => .shared) t out)
    (kept : ∀ z, D.listed z → ∀ i, (out i).get? (D.addr z) = (t i).get? (D.addr z))
    (post : R m' (fun i => {m' with store := out i})) :
    ∃ k' : I → Machine P, (∀ i, stepStrand c env (k i) y = .next (k' i) es) ∧ R m' k' ∧
      ∀ z, D.listed z → Change (D.values z) z.family (D.read z k) (D.read z k') := by
  obtain ⟨n, all⟩ := PartSteps.row (s := fun i => (k i).store) bare running found active room pending mode stack
    a.runs transfer
  have actual := all b
  rw [base] at actual
  change stepStrand c env m y = _ at actual
  rw [raw] at actual
  obtain ⟨eq, effects⟩ := StrandStep.next.inj actual
  refine ⟨_, fun i => ?_, post, fun z hz => ?_⟩
  · rw [common i, effects, eq]
    exact all i
  · have same : D.read z (fun i => {m' with store := out i}) = (fun i => (t i).get? (D.addr z)) :=
      funext (kept z hz)
    rw [same]
    exact a.changes z hz

end Kernel.Varied
