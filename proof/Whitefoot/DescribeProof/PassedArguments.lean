module

public import Whitefoot.Boundary
public import Whitefoot.Realize

/-!
# The references a call passes are those its node names (part L8)

`reference_passed`: at a step of a call, start or transfer, what is passed for a
reference parameter, and kept at the callee's binding `entryName`, selects the
places one of the paths names that the call's node gives for that argument.
The states compare the places of the references passed (`comparedApart`) and
EFF-5 the places of those paths, so this is the first step from the one to the
other, which the entry's part takes (#1992).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

variable {T K C P : Type}

/-- A row that takes its bindings to return them passes no arguments. -/
theorem takes_pass_none {copy : T → Bool} {reach : StrandReach} : ∀ {qs : List (Place × T)} {got : List Held}
    {row : Row P}, TakesToReturn copy qs got row → ∀ {s s' : Store} {acc evs : List RowEvent} {k : Control P},
      execRow reach row s acc = .ok s' evs k → k.passed = none
  | [], got, row, h, s, s', acc, evs, k, hx => by
    have h : ReturnsHeld got row := h
    unfold ReturnsHeld at h
    split at h
    · subst h
      have hx : (RowResult.ok s acc (.ret _) : RowResult P) = .ok s' evs k := hx
      cases hx
      rfl
    · obtain ⟨why, rfl, _⟩ := h
      have hx : (RowResult.stuck why : RowResult P) = .ok s' evs k := hx
      cases hx
  | q :: qs, got, row, h, s, s', acc, evs, k, hx => by
    obtain ⟨j, taken, next⟩ := h
    rcases taken with rfl | ⟨_, rfl⟩
    · simp only [execRow] at hx
      split at hx
      · exact takes_pass_none (next _) hx
      · cases hx
    · simp only [execRow] at hx
      split at hx
      · exact takes_pass_none (next _) hx
      · cases hx

/-- At a step whose row ends with a call, start or transfer, the arguments passed are
the ones the call of its node resolves to. -/
theorem refArgs_passed [DecidableEq T] [Code C P] [PointReading P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P}
    (real : RealizesCalls c env prog r) {m : Machine P} {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String}
    {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {args : List (String × Held)} (running : RunningFrame c env m s st fr) (at_ : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hb : f.body = some b) (call : (b.node i).callSite? = some site)
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (passed : ctl.passed = some args) : RefArgsRealized prog (r.placesAt m fr fn i) site args := by
  have ends := real.2.1 m s st fr fn i f b store evs ctl running at_ hf hb ran
  have node := real.1 fr.point fr.act fn i f b at_ hf hb
  cases e : b.node i with
  | call site' w =>
    rw [e] at call ends
    have same : site' = site := Option.some.inj call
    subst same
    cases ctl with
    | call entry args' dests resume =>
      have eq : args' = args := Option.some.inj passed
      subst eq
      exact (show _ ∧ _ from ends).2
    | start entry args' dest next release =>
      have eq : args' = args := Option.some.inj passed
      subst eq
      exact (show _ ∧ _ from ends).2
    | tail entry xs rel =>
      unfold NodeRealized at node
      dsimp only at node
      split at node
      · rw [node] at ran
        cases ran
      · split at node
        · obtain ⟨_, _, takes⟩ := node
          rw [takes_pass_none takes ran] at passed
          cases passed
        · rw [e] at node
          dsimp only at node
          split at node
          · split at node
            · rcases RowEnds.exec node ran with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ <;> cases eq
            · rcases RowEnds.exec node ran with ⟨_, _, _, ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, eq, _⟩⟩ <;> cases eq
          · cases node
    | _ => simp [Control.passed] at passed
  | tail site' w =>
    rw [e] at call ends
    have same : site' = site := Option.some.inj call
    subst same
    unfold NodeRealized at node
    dsimp only at node
    split at node
    · rw [node] at ran
      cases ran
    · split at node
      · obtain ⟨qs, _, takes⟩ := node
        rw [takes_pass_none takes ran] at passed
        cases passed
      · rw [e] at node
        obtain ⟨_, _, _, rfl, _⟩ := RowEnds.exec node ran
        cases passed
        exact ends
  | _ =>
    rw [e] at call
    simp [NodeView.callSite?] at call

/-- What the callee's binding for a reference parameter's entry is given
selects the places of a path the call names for the argument. -/
theorem reference_passed [DecidableEq T] [Code C P] [PointReading P] {c : C} {env : Env} {prog : Prog T K} {r : Realization T P}
    (real : RealizesCalls c env prog r) {m : Machine P} {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String}
    {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {args : List (String × Held)} (running : RunningFrame c env m s st fr) (at_ : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hb : f.body = some b) (call : (b.node i).callSite? = some site)
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (passed : ctl.passed = some args) {k : Nat} {paths : List CodePath} (arg : site.args[k]? = some (.ref paths))
    {g : Fn T K} (hg : prog.fn? site.callee = some g) {p : BoundaryParam T} (hp : g.boundary.params[k]? = some p) :
    ∃ h, (entryName p.name, h) ∈ args ∧ ∃ x ∈ paths, h.targets = some (r.placesAt m fr fn i x) := by
  obtain ⟨len, each⟩ := refArgs_passed real running at_ hf hb call ran passed
  have lt : k < args.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp arg).1 len
  have held : (args.map (·.2))[k]? = some args[k].2 := by
    rw [List.getElem?_map, List.getElem?_eq_getElem lt]
    rfl
  obtain ⟨selects, bound⟩ := each k paths args[k].2 arg held
  exact ⟨args[k].2, bound g p hg hp, selects⟩

end DescribeProof

end Kernel
