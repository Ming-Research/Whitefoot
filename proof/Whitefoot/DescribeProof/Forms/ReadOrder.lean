module

public import Whitefoot.DescribeProof.Forms.Coded

/-!
# Scope exits and successors of shared reads

The list of reads of an edge retains the order of the transfers of
`passChain`. After the first read only scope exits can remain. A shared
read's key therefore determines both its successor and all the acts up
to that successor.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

open EdgeLayout

variable {σ : StateSetting}

def LeavesOnly (acts : List (Act σ)) : Prop :=
  ∀ a ∈ acts, ∃ r, a = .leave r

theorem LeavesOnly.recover {acts : List (Act σ)} (h : LeavesOnly acts) :
    (exits acts).map Act.leave = acts := by
  induction acts with
  | nil => rfl
  | cons a acts ih =>
    obtain ⟨r, rfl⟩ := h a List.mem_cons_self
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact congrArg (List.cons (.leave r)) tail

/-- The first input takes the acts of the edge. Each further input
takes only leaves, directly from the preceding read. -/
inductive SlotOrder (last : SPt × List (Act σ)) : SPt → Bool → List (ReadSlot σ) → Prop
  | stop (p : SPt) (later : Bool) : last.1 = p → (later = true → LeavesOnly last.2) →
      SlotOrder last p later []
  | more (p : SPt) (later : Bool) (s : ReadSlot σ) (ss : List (ReadSlot σ)) :
      s.2.1.1 = p → (later = true → LeavesOnly s.2.1.2) → SlotOrder last s.1 true ss →
      SlotOrder last p later (s :: ss)

/-- Keep the parsed invariant and the exact source label together. -/
inductive SlotsAt (inv : SPos → Option LocalInvariant) : List SPos → List (ReadSlot σ) → Prop
  | nil : SlotsAt inv [] []
  | cons {pos ps v input i ss} : inv pos = some i → SlotsAt inv ps ss →
      SlotsAt inv (pos :: ps) ((v, input, i, s!"invariant {pos}") :: ss)

theorem pass_slots (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt))
      (later : Bool), (later = true → LeavesOnly start.2) →
      let walk := passChain f inv base label start passed j pts
      ∃ slots, walk.1.filterMap readSlot = pts.filterMap readSlot ++ slots ∧
        SlotOrder walk.2.1 start.1 later slots ∧ SlotsAt inv (readPositions inv passed) slots ∧
        (walk.2.2.map Prod.snd).getD [] = headerTail passed := by
  intro passed
  induction passed with
  | nil =>
    intro start j pts later only
    exact ⟨[], (List.append_nil _).symm, .stop _ _ rfl only, .nil, rfl⟩
  | cons a rest ih =>
    intro start j pts later only
    cases a with
    | header q => exact ⟨[], (List.append_nil _).symm, .stop _ _ rfl only, .nil, rfl⟩
    | invariant pos =>
      rw [passChain, readPositions, headerTail]
      cases found : inv pos with
      | none => exact ih start (j+1) pts later only
      | some i =>
        let keep := fun (a : Act σ) => match a with
          | .leave r => (rootsBefore f pos).contains r
          | _ => false
        let parts := start.2.partition keep
        let v : SPt := { base with tag := s!"{label} invariant {j}" }
        let row := (v, Into.invariant start.1 parts.2 i s!"invariant {pos}")
        have deferred : LeavesOnly parts.1 := by
          unfold parts
          rw [List.partition_eq_filter_filter]
          intro a ha
          have ok := (List.mem_filter.mp ha).2
          cases a <;> simp [keep] at ok ⊢
        have now : later = true → LeavesOnly parts.2 := by
          unfold parts
          rw [List.partition_eq_filter_filter]
          exact fun eq a ha => only eq a (List.mem_filter.mp ha).1
        obtain ⟨ss, shape, order, aligned, tail⟩ := ih (v, parts.1) (j+1) (pts ++ [row]) true (fun _ => deferred)
        refine ⟨(v, (start.1, parts.2), i, s!"invariant {pos}") :: ss, ?_, .more _ _ _ _ rfl now order, .cons found aligned, tail⟩
        rw [List.filterMap_append, List.append_assoc] at shape
        exact shape

theorem chain_slots (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    let c := chainOf f inv e
    SlotOrder c.2.2.1 (if e.call.isSome then e.callPoint else SPt.of e.src) false
      (c.2.1.filterMap readSlot) ∧
    SlotsAt inv (readPositions inv e.passed) (c.2.1.filterMap readSlot) ∧
    (c.2.2.2.map Prod.snd).getD [] = headerTail e.passed := by
  unfold chainOf
  cases e.call with
  | none =>
    obtain ⟨ss, eq, h⟩ := pass_slots f inv (SPt.of e.src) s!"edge {e.k}" e.passed
      (SPt.of e.src, e.acts) 0 [] false (by simp)
    rw [← show _ = ss from eq] at h
    exact h
  | some c =>
    let parts := c.after.partition fun | .leave _ => !e.passed.isEmpty | _ => false
    let row := (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info parts.2)
    obtain ⟨ss, eq, h⟩ := pass_slots f inv (SPt.of e.src) s!"edge {e.k}" e.passed
      (e.callPoint, parts.1) 0 [row] false (by simp)
    rw [← show _ = ss from eq] at h
    exact h

/-- Decode the next read and the exits on the way to it, or the exits
on the way to the destination when this is the last read. -/
def afterRead (key : ReadKey) : Option ReadKey × List (Act σ) :=
  let ((_, rest, groups), dst) := key
  let next := rest.head?.map fun p => ((p, rest.tail, groups.tail), dst)
  (next, (groups.head?.getD []).map Act.leave)

def nextInput (last : SPt × List (Act σ)) (rs : List (EdgeLayout.Occurrence σ)) :
    SPt × Option ReadKey × List (Act σ) :=
  match rs with
  | [] => (last.1, none, last.2)
  | r :: _ => (r.input.1, some r.key, r.input.2)

def orderedReads (last : SPt × List (Act σ)) : List (EdgeLayout.Occurrence σ) → Prop
  | [] => True
  | r :: rs => nextInput last rs = (r.point, afterRead r.key) ∧ orderedReads last rs

def plannedReads (e : SymEdge σ) (last : SPt × List (Act σ)) (ps : List SPos) (ss : List (ReadSlot σ)) :=
  (readPlans last.2 ps ss).zipWith (fun pos (point, input, i, site) =>
    ({ source := e.src, key := (pos, e.dst), point, input, inv := i, site } : EdgeLayout.Occurrence σ)) ss

theorem planned_order (e : SymEdge σ) (last : SPt × List (Act σ)) {p later ss}
    (h : SlotOrder last p later ss) :
    ∀ ps : List SPos, ss.length = ps.length →
      orderedReads last (plannedReads e last ps ss) ∧
      (nextInput last (plannedReads e last ps ss)).1 = p := by
  induction h with
  | stop p later eq _ =>
    intro ps size
    cases ps with
    | nil => exact ⟨trivial, eq⟩
    | cons => simp at size
  | more p later s ss eq _ tail ih =>
    intro ps size
    cases ps with
    | nil => simp at size
    | cons pos ps =>
      have len : ss.length = ps.length := by simpa using size
      refine ⟨⟨?_, (ih ps len).1⟩, eq⟩
      cases tail with
      | stop _ _ point only =>
        cases ps with
        | cons => simp at len
        | nil => exact Prod.ext point (Prod.ext rfl (only rfl).recover.symm)
      | more _ _ t ts point only _ =>
        cases ps with
        | nil => simp at len
        | cons => exact Prod.ext point (Prod.ext rfl (only rfl).recover.symm)

theorem edge_order (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    let c := chainOf f inv e
    orderedReads c.2.2.1 (occurrences inv c) ∧
      (nextInput c.2.2.1 (occurrences inv c)).1 =
        (if e.call.isSome then e.callPoint else SPt.of e.src) := by
  intro c
  apply planned_order c.1 c.2.2.1 (chain_slots f inv e).1
  unfold c chainOf
  cases e.call with
  | none => simpa using walk_count f inv (SPt.of e.src) s!"edge {e.k}" e.passed (SPt.of e.src, e.acts) 0 []
  | some call =>
    let parts := call.after.partition fun | .leave _ => !e.passed.isEmpty | _ => false
    let row := (e.callPoint, Into.continuation (SPt.of e.src) e.acts call.info parts.2)
    have count := walk_count f inv (SPt.of e.src) s!"edge {e.k}" e.passed
      (e.callPoint, parts.1) 0 [row]
    rw [show [row].filterMap readSlot = [] from rfl, List.length_nil, Nat.zero_add] at count
    exact count

/-- Each entry is either the first transfer, or is preceded by a
particular read. The last transfer is included, even for an empty walk. -/
def HasInput (last : SPt × List (Act σ)) (rs : List (EdgeLayout.Occurrence σ))
    (x : SPt × Option ReadKey × List (Act σ)) : Prop :=
  x = (last.1, none, last.2) ∨ ∃ r ∈ rs, x = (r.input.1, some r.key, r.input.2)

theorem input_cons {last : SPt × List (Act σ)} {r rs x} :
    HasInput last (r :: rs) x ↔ x = nextInput last (r :: rs) ∨ HasInput last rs x := by
  unfold HasInput
  simp only [List.mem_cons, nextInput]
  constructor
  · rintro (h | ⟨a, rfl | ha, eq⟩)
    · exact .inr (.inl h)
    · exact .inl eq
    · exact .inr (.inr ⟨a, ha, eq⟩)
  · rintro (h | h | ⟨a, ha, eq⟩)
    · exact .inr ⟨_, .inl rfl, h⟩
    · exact .inl h
    · exact .inr ⟨a, .inr ha, eq⟩

theorem ordered_inputs {last : SPt × List (Act σ)} {rs : List (EdgeLayout.Occurrence σ)}
    (order : orderedReads last rs) (x : SPt × Option ReadKey × List (Act σ)) :
    HasInput last rs x ↔ x = nextInput last rs ∨ ∃ a ∈ rs, x = (a.point, afterRead a.key) := by
  induction rs with
  | nil => simp [HasInput, nextInput]
  | cons r rs ih =>
    obtain ⟨head, tail⟩ := order
    rw [input_cons, ih tail, head]
    constructor
    · rintro (h | h | ⟨a, ha, eq⟩)
      · exact .inl h
      · exact .inr ⟨_, List.mem_cons_self, h⟩
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, eq⟩
    · rintro (h | ⟨a, ha, eq⟩)
      · exact .inl h
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact .inr (.inl eq)
        · exact .inr (.inr ⟨a, ha, eq⟩)

theorem edge_inputs (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ)
    {x : SPt × Option ReadKey × List (Act σ)} :
    let c := chainOf f inv e
    let rs := occurrences inv c
    HasInput c.2.2.1 rs x →
      x.1 = (if e.call.isSome then e.callPoint else SPt.of e.src) ∨
      ∃ a ∈ rs, x = (a.point, afterRead a.key) := by
  intro c rs h
  obtain ⟨order, first⟩ := edge_order f inv e
  exact ((ordered_inputs order x).mp h).imp_left fun eq => (congrArg Prod.fst eq).trans first

/-- A successor of a shared read belongs to every edge through it. -/
theorem shared_next (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ)
    {a : EdgeLayout.Occurrence σ} (ha : a ∈ occurrences inv (chainOf f inv e))
    {key : ReadKey} (same : a.key = key) :
    HasInput (chainOf f inv e).2.2.1 (occurrences inv (chainOf f inv e)) (a.point, afterRead key) := by
  rw [← same]
  exact (ordered_inputs (edge_order f inv e).1 _).mpr (.inr ⟨a, ha, rfl⟩)

end Kernel.DescribeProof.Formed
