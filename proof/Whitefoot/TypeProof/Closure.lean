import Whitefoot.Chapter6Statements

/-! # Entry checks, L3 piece 14

The closure fixes the list of callers. Both the nominal schedule and
the heap answers refer to that list. Completion needs only a finite
collection of individual bounds, including for entries that will fail.
-/

namespace Kernel
open Modules (Program Params Inst DeclRef EntryDecl BoundUnit)
open L3

namespace L3

def ClosureKeys (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef)
    (vs : List (Inst × Option Nat)) : Prop :=
  ∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
    ∀ key, key ∈ vs.map Prod.fst ↔ ∃ i, Reachable pr l3 p r i ∧ key = enc.pack i

/-- The closure walk alone. Neither the instance checks nor the heap
queries have to succeed for the walk to cover the reachable functions. -/
structure ClosedWalk (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (fuel : Nat) : Prop where
  order : BreadthFirst (Modules.succsOf pr (p.typed pr l3)) r
    (Modules.closure pr fuel (p.typed pr l3) r)
  keys : ClosureKeys pr l3 p r (Modules.closure pr fuel (p.typed pr l3) r)
  stable : ∀ more, fuel ≤ more →
    let typed := p.typed pr l3
    Modules.closureEnds pr more typed r = true ∧
      Modules.closure pr more typed r = Modules.closure pr fuel typed r
  report :
    let typed := p.typed pr l3
    let vs := Modules.closure pr fuel typed r
    (∀ x ∈ vs, (Modules.usesHeapOnOwn pr fuel typed x.1).isSome = true) →
      Modules.noHeapReport pr fuel typed r = heapReport pr fuel typed vs

/-- The function check at a reachable key is independent of the schedule.
The bound on a schedule is for a fixed, complete list of callers.
A completed schedule preserves the whole array, including request sites. -/
def VisitsAt (visit : NominalVisits) (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Prop :=
  let typed := p.typed pr l3
  let checks := entryChecks visit pr l3 p
  (∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
    ∀ i, Reachable pr l3 p r i → CheckedAt enc pr l3 p i) ∧
  ∀ fuel, Modules.closureEnds pr fuel typed r = true →
    let vs := Modules.closure pr fuel typed r
    BreadthFirst (Modules.succsOf pr typed) r vs → ClosureKeys pr l3 p r vs →
    (FiniteSet (Needed pr l3 p r) →
      ∃ n, ∀ more, n ≤ more → (checks.schedule more typed vs).2 = true) ∧
    ((checks.schedule fuel typed vs).2 = true →
      let run := Modules.runEntry pr fuel checks typed r
      (∀ more, fuel ≤ more → checks.schedule more typed vs = checks.schedule fuel typed vs) ∧
      CheckedNominals pr l3 p r run ∧ CheckedReports pr l3 p run ∧
      ∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
        (run.reports = [] ↔ EntrySuccess enc pr l3 p r))

end L3

/-- Part 2. Successors follow from the view, as in part 13's
`successors_of_view`. Only existence of an ending fuel needs the finite
set supplied by FN-6. -/
def ClosureWalkExact : Prop :=
  ∀ pr l3 p r, Entry pr l3 p r →
    (∃ enc, EncodingFaithful enc ∧ ViewOf enc pr l3 p) →
    let typed := p.typed pr l3
    (∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p → Successors enc pr l3 p r) ∧
    (FiniteSet (Reachable pr l3 p r) → ∃ n, Modules.closureEnds pr n typed r = true) ∧
    ∀ fuel, Modules.closureEnds pr fuel typed r = true → ClosedWalk pr l3 p r fuel

/-- Part 3 also proves HeapWalkDecides. Even a failing instance can
contribute a root that the no-heap requirement has to examine. -/
def RootWalksDecide : Prop :=
  ∀ pr l3 sel p u, ModulesPass pr l3 sel p u →
    UsesRows pr (Inventory.ofProgram pr l3 p) → RowsInDomain pr l3 →
    CallTargetsSelected pr l3 p → DefinitionRecords pr l3 p → FiniteInstances pr l3 p →
    ∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
    ∀ r, Entry pr l3 p r → ∀ i, Reachable pr l3 p r i →
    ∀ ref ∈ Modules.typesOf (p.typed pr l3) (enc.pack i),
      ∃ n, ∀ fuel, n ≤ fuel → (Modules.holdsHeap pr fuel ref).isSome = true

/-- Part 4 supplies one schedule for all programs and fuels. -/
def EntryChecksExact : Prop :=
  ∃ visit, ∀ pr l3 sel p u, ModulesPass pr l3 sel p u →
    ∀ r, Entry pr l3 p r → VisitsAt visit pr l3 p r

/-- Part 5. Replacing the graph entries preserves each run, including
whether its schedule ended, for any choice of the schedule. -/
def AllEntryChecksIndependent : Prop :=
  ∀ visit pr fuel l3 p, EntryChecksIndependent visit pr fuel l3 p

/-! ## Reading the executable check -/

/-- With a named entry, acceptance goes through the verdicts of the
whole bound unit, then through the completion test on every entry. -/
theorem check_accept_walks_end (visit : NominalVisits) (pr : Params) (fuel : Nat)
    (l3 : L3Params) (sel : Modules.Select) (supplied : DeclRef → Bool) (p : Program)
    (hs : Modules.SelectsByContent sel)
    (ha : Modules.check pr fuel sel (chapter6Judgments pr l3) (entryChecks visit pr l3 p)
      supplied (p.typed pr l3) = .accept) :
    ∀ e ∈ Modules.namedEntries (p.typed pr l3),
      (∃ u, RawModulesPass pr l3 sel p u) ∧
      Modules.entryWalksEnd pr fuel (entryChecks visit pr l3 p) (p.typed pr l3) e = true := by
  intro e he
  simp only [Modules.check] at ha
  split at ha <;> try contradiction
  rename_i u bound
  split at ha <;> try contradiction
  cases entries : Modules.namedEntries (p.typed pr l3) with
  | nil => simp [entries] at he
  | cons first rest =>
    rw [entries] at he
    simp only [entries] at ha
    obtain ⟨passed, ended⟩ := Modules.composeEntries_accept ha
    exact ⟨⟨u, hs, bound, passed⟩, ended e he⟩

namespace L3

variable {pr : Params} {l3 : L3Params} {p : Program} {r : DeclRef} {fuel : Nat}
  {visit : NominalVisits} {sel : Modules.Select} {u : BoundUnit}

theorem entryWalksEnd_iff {α : Type} (pr : Params) (fuel : Nat) (checks : Modules.InstanceChecks α)
    (typed : Program) (e : EntryDecl) :
    let r := Modules.entryFunction typed.ownRoot e
    Modules.entryWalksEnd pr fuel checks typed e = true ↔
      Modules.closureEnds pr fuel typed r = true ∧ Modules.scheduleEnds pr fuel checks typed e = true ∧
      (e.noHeap = true → ∀ x ∈ Modules.closure pr fuel typed r,
        (Modules.usesHeapOnOwn pr fuel typed x.1).isSome = true) := by
  cases h : e.noHeap <;>
    simp [Modules.entryWalksEnd, Modules.walkEntry, Modules.scheduleEnds, Modules.closure,
      Modules.closureEnds, Modules.heapAnswers, h, Option.all, List.all_eq_true, and_assoc]

theorem entryConditions_eq {α : Type} (pr : Params) (fuel : Nat) (checks : Modules.InstanceChecks α)
    (supplied : DeclRef → Bool) (typed : Program) (u : BoundUnit) (e : EntryDecl) :
    let r := Modules.entryFunction typed.ownRoot e
    Modules.entryConditions pr fuel checks supplied typed u e =
      (u.modules.flatMap (Modules.pendingDecls typed supplied) ++
        (Modules.runEntry pr fuel checks typed r).reports ++
        (if e.noHeap then (Modules.noHeapReport pr fuel typed r).toList else [])).map
          fun x => (Modules.Stage.semantic, x) := by
  cases h : e.noHeap <;>
    simp [Modules.entryConditions, Modules.finishEntry, Modules.walkEntry, Modules.runEntry,
      Modules.noHeapReport, Modules.closure, h]

/-! ## One fuel for a finite family of walks -/

private theorem commonBound {α : Type} (xs : List α) (P : α → Nat → Prop)
    (each : ∀ x ∈ xs, ∃ n, ∀ k, n ≤ k → P x k) :
    ∃ n, ∀ k, n ≤ k → ∀ x ∈ xs, P x k := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := each x List.mem_cons_self
    obtain ⟨b, hb⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    refine ⟨max a b, fun k hk y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | h
    · exact ha k (Nat.max_le.mp hk).1
    · exact hb k (Nat.max_le.mp hk).2 y h

private theorem usesHeap_decided (pr : Params) (fuel : Nat) (typed : Program) (i : Inst)
    (h : ∀ ref ∈ Modules.typesOf typed i, (Modules.holdsHeap pr fuel ref).isSome = true) :
    (Modules.usesHeapOnOwn pr fuel typed i).isSome = true := by
  have all : ((Modules.typesOf typed i).map (Modules.holdsHeap pr fuel)).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨ref, href, rfl⟩ := List.mem_map.mp ha
    exact h ref href
  unfold Modules.usesHeapOnOwn
  split
  · rfl
  · simp only [all, ite_true]
    split <;> rfl

private theorem heap_bound (roots : RootWalksDecide) (passed : ModulesPass pr l3 sel p u)
    (rows : UsesRows pr (Inventory.ofProgram pr l3 p)) (domain : RowsInDomain pr l3)
    (targets : CallTargetsSelected pr l3 p) (records : DefinitionRecords pr l3 p)
    (finite : FiniteInstances pr l3 p)
    (entry : Entry pr l3 p r) (enc : Encoding) (faithful : EncodingFaithful enc)
    (view : ViewOf enc pr l3 p) {vs : List (Inst × Option Nat)} (keys : ClosureKeys pr l3 p r vs) :
    ∃ n, ∀ k, n ≤ k → ∀ x ∈ vs, (Modules.usesHeapOnOwn pr k (p.typed pr l3) x.1).isSome = true := by
  apply commonBound vs (fun x k => (Modules.usesHeapOnOwn pr k (p.typed pr l3) x.1).isSome = true)
  intro x hx
  obtain ⟨i, reach, eq⟩ := (keys enc faithful view x.1).mp (List.mem_map_of_mem hx)
  rw [eq]
  obtain ⟨n, hn⟩ := commonBound (Modules.typesOf (p.typed pr l3) (enc.pack i))
    (fun ref k => (Modules.holdsHeap pr k ref).isSome = true)
    (roots pr l3 sel p u passed rows domain targets records finite enc faithful view r entry i reach)
  exact ⟨n, fun k hk => usesHeap_decided _ _ _ _ (hn k hk)⟩

/-! ## Stability and coverage of completed walks -/

private theorem same_answers (heap : HeapWalkDecides) (passed : ModulesPass pr l3 sel p u)
    (entry : Entry pr l3 p r) (enc : Encoding) (faithful : EncodingFaithful enc)
    (view : ViewOf enc pr l3 p) {vs : List (Inst × Option Nat)} (keys : ClosureKeys pr l3 p r vs)
    (done : ∀ x ∈ vs, (Modules.usesHeapOnOwn pr fuel (p.typed pr l3) x.1).isSome = true)
    (more : Nat) (le : fuel ≤ more) :
    Modules.heapAnswers pr more (p.typed pr l3) vs = Modules.heapAnswers pr fuel (p.typed pr l3) vs := by
  unfold Modules.heapAnswers
  apply List.map_congr_left
  intro x hx
  have decided := done x hx
  obtain ⟨i, reach, eq⟩ := (keys enc faithful view x.1).mp (List.mem_map_of_mem hx)
  rw [eq] at decided ⊢
  cases hb : Modules.usesHeapOnOwn pr fuel (p.typed pr l3) (enc.pack i) with
  | none => simp [hb] at decided
  | some b =>
    rw [(heap.2 pr l3 sel p u passed enc faithful view r entry i reach fuel b hb).1 more le]

private theorem same_walk {α : Type} (pr : Params) (checks : Modules.InstanceChecks α)
    (typed : Program) (e : EntryDecl) (fuel more : Nat)
    (ends : Modules.closureEnds pr more typed (Modules.entryFunction typed.ownRoot e) =
      Modules.closureEnds pr fuel typed (Modules.entryFunction typed.ownRoot e))
    (functions : Modules.closure pr more typed (Modules.entryFunction typed.ownRoot e) =
      Modules.closure pr fuel typed (Modules.entryFunction typed.ownRoot e))
    (schedule : let vs := Modules.closure pr fuel typed (Modules.entryFunction typed.ownRoot e)
                checks.schedule more typed vs = checks.schedule fuel typed vs)
    (answers : let vs := Modules.closure pr fuel typed (Modules.entryFunction typed.ownRoot e)
               e.noHeap = true → Modules.heapAnswers pr more typed vs = Modules.heapAnswers pr fuel typed vs) :
    Modules.walkEntry pr more checks typed e = Modules.walkEntry pr fuel checks typed e ∧
    Modules.runEntry pr more checks typed (Modules.entryFunction typed.ownRoot e) =
      Modules.runEntry pr fuel checks typed (Modules.entryFunction typed.ownRoot e) := by
  constructor
  · have both : Modules.closureLoop pr typed more [0] [(⟨Modules.entryFunction typed.ownRoot e, [], []⟩, none)] =
        Modules.closureLoop pr typed fuel [0] [(⟨Modules.entryFunction typed.ownRoot e, [], []⟩, none)] :=
      Prod.ext functions ends
    dsimp only [Modules.closure] at schedule answers
    by_cases h : e.noHeap = true
    · simp only [Modules.walkEntry, both, schedule, ite_eq_left h, answers h]
    · simp only [Modules.walkEntry, both, schedule, ite_eq_right h]
  · simp only [Modules.runEntry, functions, schedule]

private theorem coverage (heap : HeapWalkDecides) (passed : ModulesPass pr l3 sel p u)
    (enc : Encoding) (faithful : EncodingFaithful enc) (view : ViewOf enc pr l3 p)
    (selected : ∀ e, Selected pr l3 p e → Entry pr l3 p (Modules.entryFunction (p.typed pr l3).ownRoot e))
    (successors : ∀ r, Entry pr l3 p r → ∀ a, EncodingFaithful a → ViewOf a pr l3 p →
      Successors a pr l3 p r)
    (closed : ∀ r, Entry pr l3 p r → Modules.closureEnds pr fuel (p.typed pr l3) r = true →
      ClosedWalk pr l3 p r fuel)
    (visits : ∀ r, Entry pr l3 p r → VisitsAt visit pr l3 p r)
    (supplied : DeclRef → Bool) : EntryCoverage visit pr fuel l3 supplied p u := by
  dsimp only [EntryCoverage]
  intro e he ended
  let typed := p.typed pr l3
  let r := Modules.entryFunction typed.ownRoot e
  let checks := entryChecks visit pr l3 p
  have entry := selected e he
  obtain ⟨finished, scheduled, decided⟩ := (entryWalksEnd_iff pr fuel checks typed e).mp ended
  have walk := closed r entry finished
  obtain ⟨atKey, schedule⟩ := visits r entry
  obtain ⟨stable, nominals, reports, success⟩ :=
    (schedule fuel finished walk.order walk.keys).2 scheduled
  refine ⟨entry, walk.order, ?_, ?_, walk.report, nominals, reports, success, ?_⟩
  · intro more le
    obtain ⟨ends, functions⟩ := walk.stable more le
    obtain ⟨same, run⟩ := same_walk pr checks typed e fuel more (ends.trans finished.symm)
      functions (stable more le) (fun h =>
        same_answers heap passed entry enc faithful view walk.keys (decided h) more le)
    unfold Modules.entryWalksEnd Modules.entryConditions
    rw [same, run]
    exact ⟨ended, rfl, rfl, rfl⟩
  · intro a ha hv
    exact ⟨successors r entry a ha hv, walk.keys a ha hv, atKey a ha hv⟩
  · rw [entryConditions_eq]
    by_cases h : e.noHeap = true
    · rw [ite_eq_left h, ite_eq_left h, walk.report (decided h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]

/-- One maximum over the selected entries. At each entry, first fix a
complete closure, then bound the schedule and the roots on that list.
The empty list needs no fuel. -/
private theorem all_end (roots : RootWalksDecide) (passed : ModulesPass pr l3 sel p u)
    (rows : UsesRows pr (Inventory.ofProgram pr l3 p)) (domain : RowsInDomain pr l3)
    (targets : CallTargetsSelected pr l3 p) (records : DefinitionRecords pr l3 p)
    (finite : FiniteInstances pr l3 p)
    (enc : Encoding) (faithful : EncodingFaithful enc) (view : ViewOf enc pr l3 p)
    (selected : ∀ e, Selected pr l3 p e → Entry pr l3 p (Modules.entryFunction (p.typed pr l3).ownRoot e))
    (closed : ∀ r, Entry pr l3 p r → ∃ n, Modules.closureEnds pr n (p.typed pr l3) r = true ∧
      ClosedWalk pr l3 p r n)
    (visits : ∀ r, Entry pr l3 p r → VisitsAt visit pr l3 p r) :
    ∃ n, ∀ k, n ≤ k → ∀ e, Selected pr l3 p e →
      Modules.entryWalksEnd pr k (entryChecks visit pr l3 p) (p.typed pr l3) e = true := by
  let typed := p.typed pr l3
  let checks := entryChecks visit pr l3 p
  suffices h : ∃ n, ∀ k, n ≤ k → ∀ e ∈ Modules.namedEntries typed, Selected pr l3 p e →
      Modules.entryWalksEnd pr k checks typed e = true by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, fun k hk e he => hn k hk e he.1 he⟩
  apply commonBound (Modules.namedEntries typed)
    (fun e k => Selected pr l3 p e → Modules.entryWalksEnd pr k checks typed e = true)
  intro e _
  by_cases he : Selected pr l3 p e
  · let r := Modules.entryFunction typed.ownRoot e
    have entry := selected e he
    obtain ⟨a, ended, walk⟩ := closed r entry
    obtain ⟨b, schedule⟩ := ((visits r entry).2 a ended walk.order walk.keys).1
      (finite.2 r entry).2.2.2.1
    obtain ⟨c, answers⟩ := heap_bound roots passed rows domain targets records finite entry enc faithful view walk.keys
    refine ⟨max a (max b c), fun k hk _ => ?_⟩
    obtain ⟨ha, hbc⟩ := Nat.max_le.mp hk
    obtain ⟨hb, hc⟩ := Nat.max_le.mp hbc
    obtain ⟨done, same⟩ := walk.stable k ha
    apply (entryWalksEnd_iff pr k checks typed e).mpr
    refine ⟨done, ?_, fun _ => ?_⟩
    · unfold Modules.scheduleEnds
      rw [same]
      exact schedule k hb
    · rw [same]
      exact answers k hc
  · exact ⟨0, fun _ _ h => False.elim (he h)⟩

end L3

/-- The same schedule witnesses existence, coverage and MOD-9.
Only existence needs FN-6's finite sets, selection of the written
call targets and the type guarantees of the external interfaces. -/
theorem acceptedClosureEnds_of_parts (closure : ClosureWalkExact) (heap : HeapWalkDecides)
    (roots : RootWalksDecide) (checks : EntryChecksExact) (independent : AllEntryChecksIndependent)
    (sources : TypedViewSources) (instances : InstancesFinite) : AcceptedClosureEnds := by
  obtain ⟨visit, visits⟩ := checks
  refine ⟨visit, independent visit, ?_⟩
  intro pr l3 sel supplied p
  refine ⟨?_, fun fuel => check_accept_walks_end visit pr fuel l3 sel supplied p⟩
  intro u passed
  obtain ⟨formed, fn6, _, entries, _⟩ := sources.2.1 pr l3 sel p u passed
  obtain ⟨enc, faithful, views⟩ := sources.2.2
  have view := (views pr l3 sel p u passed).1
  have selected := fun e he => (entries e he).1
  have walks := fun r hr => closure pr l3 p r hr ⟨enc, faithful, view⟩
  have exactVisits := visits pr l3 sel p u passed
  constructor
  · intro rows targets domain records
    have finite := (instances pr l3 p formed fn6 ⟨u, passed.raw.bound⟩ targets).1
    refine L3.all_end roots passed rows domain targets records finite enc faithful view selected ?_ exactVisits
    intro r hr
    obtain ⟨n, hn⟩ := (walks r hr).2.1 (finite.2 r hr).1
    exact ⟨n, hn, (walks r hr).2.2 n hn⟩
  · intro fuel
    exact L3.coverage heap passed enc faithful view selected (fun r hr => (walks r hr).1)
      (fun r hr => (walks r hr).2.2 fuel) exactVisits supplied

end Kernel
