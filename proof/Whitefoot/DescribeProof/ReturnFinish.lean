module

public import Whitefoot.DescribeProof.CallWay
public import Whitefoot.DescribeProof.ReturnLeaves
public import Whitefoot.DescribeProof.RootTypes.Roots

/-!
# The scope ends after a result is taken (part L8, #2187)

Once the result stands where the statement has it, only scope ends are left
of a call's continuation. Some are taken at the continuation, and an edge
that passes a loop header or a join leaves the others to the walk. No valid
reference selects a binding that ends in either way, so one argument gives
both.
-/

@[expose] public section


namespace Kernel.DescribeProof.Arrivals

open StrandLocal FormsProof StateProof _root_.Kernel.DescribeProof.Formed

section State

variable {σ : StateSetting} {b : ArrivalAt σ} {v : SValuation}

private theorem named_leaves : ∀ {gone : List (Act σ)}, AllLeave gone → ∀ {S : State σ}, FormalsNamed S →
    FormalsNamed (S.applyAll gone)
  | [], _, _, h => h
  | a :: gone, all, S, h => by
    obtain ⟨x, rfl⟩ := all a List.mem_cons_self
    exact named_leaves all.tail (S := S.leave x) (h.fewer fun e mem => (List.mem_filter.1 mem).1)

private theorem follow_leaves : ∀ {gone : List (Act σ)} {S : State σ},
    (∀ a ∈ gone, ∃ x, a = .leave x ∧ S.formal? x = none) → versionsFollow σ S v b = true →
      versionsFollow σ (S.applyAll gone) v b = true
  | [], _, _, h => h
  | a :: gone, S, own, h => by
    obtain ⟨x, rfl, plain⟩ := own a List.mem_cons_self
    refine follow_leaves (S := S.leave x) (fun c mem => ?_) (versions_leave plain h)
    obtain ⟨y, eq, other⟩ := own c (List.mem_cons_of_mem _ mem)
    exact ⟨y, eq, leave_own other⟩

/-- A binding no valid reference selects a place of can end at the arrival:
the history before is as good after. -/
theorem unselected_leaves {S : State σ} {act : ActId}
    {t : History} (valid : ∀ r ∈ S.roots, σ.refValid b.history (.binding act r.1) = refValid t (.binding act r.1))
    (refs : RefsLast S act t b) {x : String} (place : b.place x = some (.binding act x))
    (away : OwnUnselected t act (.binding act x)) : historyLeft S b b x = true := by
  refine history_left_at_return fun r mem _ p at_ h get ref ok q sel => ?_
  obtain ⟨rfl, bound⟩ := refs r mem p at_ h get ref
  have ok : refValid t (.binding act r.1) = true := (valid r mem).symm.trans ok
  obtain ⟨i, last⟩ := bound ok
  have leaving : b.leaving x = [.binding act x] := by
    unfold ArrivalAt.leaving
    rw [place]
    rfl
  rw [leaving]
  exact fun hit => away _ i _ _ last ok q sel (List.mem_singleton.1 hit)

end State

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

/-- With the result in place at `b`, whose state is `S`, the scope ends the
continuation takes (`taken`) and those the walk takes (`late`) leave what the
walk starts from. `b` may still hold a temporary the machine never had, as
long as it ends here. -/
theorem finish (reads : ReadsTrace (R.setting src) (R.history src)) (laws : StateLaws (R.setting src))
    {S : State (R.setting src)} {b : ArrivalAt (R.setting src)} (wf : S.WellFormed = true) (named : FormalsNamed S)
    (valid : ∀ r ∈ S.roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
      refValid m.trace (.binding f.readAct r.1))
    (refs : RefsLast S f.readAct m.trace b)
    (holds : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ v, m.store.get? p = some v →
      b.store.get? p = some v ∧ ((R.setting src).refValid b.history p.root = true →
        ∀ q ∈ heldPlaces v, b.store.get? q = m.store.get? q))
    {Z : Root → Prop} (same : SameOn Z b.store m.store) (constants : ∀ k, Z (.constant k))
    {taken late : List (Act (R.setting src))}
    (placed : ∀ r ∈ ((S.applyAll taken).applyAll late).roots, ∀ p, b.place r.1 = some p → Z p.root)
    (each : ∀ a ∈ taken ++ late, ∃ x pos, a = .leave (binderName x pos) ∧
      b.place (binderName x pos) = some (.binding f.readAct (binderName x pos)) ∧
      OwnUnselected m.trace f.readAct (.binding f.readAct (binderName x pos)))
    {inputs : SValuation → Prop}
    (follow : ∀ v, inputs v → CoversUnder (R.setting src) S b v → versionsFollow (R.setting src) S v b = true)
    (slots : ∀ out, ActsTaken (R.setting src) S taken b b inputs out → ∀ v, out v →
      slotsAgree (R.setting src) (S.applyAll taken).readMeasures v (R.reading src m prior s f) f.readAct
        (hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act)
          f.point f.readAct) = true) :
    ∃ out, ActsTaken (R.setting src) S taken b b inputs out ∧
      TakenResult R src m prior s f (S.applyAll taken).readMeasures late b out := by
  have allTaken : AllLeave taken := fun a mem => by
    obtain ⟨_, _, eq, _⟩ := each a (List.mem_append_left _ mem)
    exact ⟨_, eq⟩
  have allLate : AllLeave late := fun a mem => by
    obtain ⟨_, _, eq, _⟩ := each a (List.mem_append_right _ mem)
    exact ⟨_, eq⟩
  obtain ⟨out, took, follows⟩ := held_operands_leave (gone := taken) laws wf named (fun a mem => by
    obtain ⟨x, pos, eq, place, away⟩ := each a (List.mem_append_left _ mem)
    exact ⟨x, pos, eq, unselected_leaves valid refs place away⟩) follow
  let T := (S.applyAll taken).readMeasures
  have kept := readMeasures_kept (S.applyAll taken)
  have old : ∀ r ∈ T.roots, r ∈ S.roots := fun r mem => by
    rw [show T.roots = _ from kept.roots] at mem
    exact Formed.leaves_roots allTaken r mem
  have namedT : FormalsNamed T := (named_leaves allTaken named).same kept.known
  refine ⟨out, took, ?_, ?_, ?_, ?_, fun v hv _ => slots out took v hv⟩
  · intro rest perm
    refine leaves_chain_own reads rest (leaves_first (fun r mem => valid r (old r mem))
      fun _ mem => absurd (mem_ended.mp mem).1 List.not_mem_nil) (fun r mem => refs r (old r mem)) ?_
    intro a mem
    obtain ⟨x, pos, eq, place, away⟩ := each a (List.mem_append_right _ (perm.mem_iff.mp mem))
    exact ⟨_, eq, place, .inr away⟩
  · unfold Reader.holdsAt
    refine List.all_eq_true.2 fun r mem => ?_
    cases T.formal? r.1 with
    | some _ => rfl
    | none =>
      rw [Option.isSome_none, Bool.false_or, Option.all_eq_true]
      intro p place
      rw [Option.all_eq_true]
      intro v there
      obtain ⟨here, leads⟩ := holds r (old r mem) p place v there
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · show sameHeld (b.store.get? p) (some v) = true
        rw [here]
        exact sameHeld_self _
      · cases ok : (R.setting src).refValid b.history p.root with
        | false => rfl
        | true =>
          rw [Bool.not_true, Bool.false_or]
          refine List.all_eq_true.2 fun q hq => ?_
          rw [leads ok q hq]
          exact sameHeld_self _
  · refine sameOn_fewer same ?_
    rintro _ (⟨k, rfl⟩ | ⟨r, mem, p, place, rfl⟩)
    · exact constants k
    · have roots := (leaves_same allLate (S := S.applyAll taken) (T := T) kept.roots kept.known).1
      rw [roots] at mem
      exact placed r mem p place
  · intro v hv cover
    refine follow_leaves (fun a mem => ?_) (follows v hv cover)
    obtain ⟨x, pos, eq, _⟩ := each a (List.mem_append_right _ mem)
    exact ⟨_, eq, namedT.own (binder_own x pos)⟩

/-- Where the arrival holds what the machine does at each root it places,
its references are the machine's and so are the places they select. -/
theorem same_holds {S : State (R.setting src)} {b : ArrivalAt (R.setting src)} {Z : Root → Prop}
    (logged : ExitHistory.Logged m.store m.trace) (same : SameOn Z b.store m.store)
    (valid : ∀ r ∈ S.roots, (R.setting src).refValid b.history (.binding f.readAct r.1) =
      refValid m.trace (.binding f.readAct r.1))
    (placed : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → Z p.root)
    (whole : ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ h, m.store.get? p = some h →
      h.targets.isNone = false → p = .binding f.readAct r.1)
    (within : ∀ x h, m.store.get? (Place.binding f.readAct x) = some h →
      refValid m.trace (.binding f.readAct x) = true → ∀ q ∈ h.places, Z q.root) :
    RefsLast S f.readAct m.trace b ∧ ∀ r ∈ S.roots, ∀ p, b.place r.1 = some p → ∀ v, m.store.get? p = some v →
      b.store.get? p = some v ∧ ((R.setting src).refValid b.history p.root = true →
        ∀ q ∈ heldPlaces v, b.store.get? q = m.store.get? q) := by
  refine ⟨placed_refs logged same placed whole, fun r mem p place v there =>
    ⟨(same.get? p.path (placed r mem p place)).symm.trans there, fun ok q hq => ?_⟩⟩
  have refers : v.targets.isNone = false := by
    cases v with
    | owned _ => cases hq
    | ref | range => rfl
  obtain rfl := whole r mem p place v there refers
  exact (same.get? q.path (within r.1 v there ((valid r mem).symm.trans ok) q
    (List.mem_append_left _ (by cases v <;> exact hq)))).symm

end Kernel.DescribeProof.Arrivals
