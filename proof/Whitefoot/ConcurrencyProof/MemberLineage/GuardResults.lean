module

public import Whitefoot.ConcurrencyProof.MemberLineage.History
public import Whitefoot.Rows

/-! # Reading the caller's result after a guard call

Recover the original header at the wait that installed this attempt.
The point of the helper at its return need not name an atomic statement.
-/

@[expose] public section

namespace Kernel.Lineage

/-- Both the direct source lookup and its memoized version read only
the delivered binding. The extra target handles do not affect the test. -/
theorem readsResult_of_header {g : GuardAttempt SourcePt} {info : PosLookup}
    {prm : RowParams} {src : Source} {pt : SourcePt}
    (selected : g.header.resultBinding = some g.name)
    (header : g.header = { atomicHeaderBy info prm src pt g.receiver with beside := g.header.beside }) :
    ReadsResult g := by
  intro holding store answer reads run
  rw [header] at selected run
  change (atomicHeaderBy info prm src pt g.receiver).resultBinding = some g.name at selected
  change evalTest holding ((atomicHeaderBy info prm src pt g.receiver).test []) store [] =
    .ok (answer, reads) at run
  have source : ∃ pi ro, atomicHeaderBy info prm src pt g.receiver =
      atomicHeader prm src pt g.receiver pi ro := by
    unfold atomicHeaderBy at selected ⊢
    cases fn : src.fn? pt.fn with
    | none => simp [fn] at selected
    | some f =>
      cases lookup : info f pt.pos with
      | none => simp [fn, lookup] at selected
      | some pi =>
        cases choice : atomicChoice prm src pt (atomicTargets pi.stmt).length with
        | error => simp [fn, lookup, choice] at selected
        | ok pair =>
          obtain ⟨_, ro⟩ := pair
          refine ⟨pi, ro, ?_⟩
          try rw [lookup]
          try rw [choice]
          all_goals rfl
  obtain ⟨pi, ro, eq⟩ := source
  rw [eq] at selected run
  rw [atomicHeader_result_read selected run]
  intro acc mem
  obtain rfl := List.mem_singleton.mp mem
  rfl

/-- Instantiate the locality condition using header recovery at the
waiting frame. This requires no information about the returned value
or the store in which the decision runs. -/
theorem waitReads_of_source {C : Type} [Code C SourcePt] {c : C} {env : Env} {last : Machine SourcePt}
    (headers : ∀ u, PassesThrough c env last u → ∀ x ∈ u.strands, ∀ o h seen next,
      x.mode = .atomic o h seen next → h.resultBinding ≠ none →
      ∃ f fs info prm src, x.frames = f :: fs ∧
        h = { atomicHeaderBy info prm src f.point f.act with beside := h.beside }) :
    WaitReads c env last := by
  intro m s g u rest saved
  obtain ⟨src, v, first, later⟩ := saved.later
  obtain ⟨x, mem, _, stack, seen, waiting⟩ := saved.caller
  obtain ⟨f, fs, frames, receiver, _⟩ := saved.head
  obtain ⟨p, ps, info, prm, source, eq, header⟩ :=
    headers u ⟨saved.before, .step _ _ _ src first (append later rest)⟩ x mem _ _ _ _ waiting
      (by rw [saved.selected]; simp)
  rw [stack, frames] at eq
  have point := (List.cons.inj eq).1
  subst p
  refine readsResult_of_header (info := info) (prm := prm) (src := source) (pt := f.point)
    saved.selected ?_
  rw [receiver]
  exact header

end Kernel.Lineage
