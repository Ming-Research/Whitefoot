import Whitefoot.CallProof.WriteCalls
import Whitefoot.DescribeProof.EntryArguments

/-! # Keep the supplied row entry alongside the indexed operation [PAR-1] -/

namespace Kernel.CallProof

open StateProof DescribeProof.EntryArguments

/-- The writing branch of the supplied comparison. In particular a
descriptor dependency cannot stand for a declared length write. -/
def writingPart (part : ComparedPart) (q : Place) : Bool :=
  part.declared.isSome && !part.support && !part.contractRead && !part.descriptor &&
    part.writes && part.place.covers q

variable {T P K : Type} [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K]
  {r : Realization T P} {m : Machine P} {fr : Frame P} {fn : String} {i : Nat}
  {o : OverlapAt T} {v : Valuation} {actual : Boundary T K} {site : CallSite}
  {ch : String → CodePath} {targets : String → Option Sel}

/-- Preserve the particular declaration used by the non-contract arm
of located_effect. No choice from projected node contributions is needed. -/
theorem supplied_write_source
    (paths : DirectPaths r m fr fn i site actual o v ch targets)
    {part : ComparedPart} (origin : EntryApart.ArgumentOrigin actual o v m.store targets part)
    {a : Access} (permitted : writingPart part a.place = true) :
    ∃ region en j ps h rowIndex,
      part.declared = some region ∧ actual.row[rowIndex]? = some en ∧
      en.root = part.argument ∧ writtenAs region en.steps = true ∧ en.cat = .writes ∧
      actual.params.findIdx? (·.name == en.root) = some j ∧ site.args[j]? = some (.ref ps) ∧
      ps[h]? = some (ch en.root) ∧ part.place.covers a.place = true ∧
      let effect : CallEffect := ⟨j, ⟨true, { ch en.root with
        steps := (ch en.root).steps ++ en.steps.map (substStep actual site.args) }⟩, some en.steps⟩
      (actual.substRow site.args)[(({ actual with row := actual.row.take rowIndex } : Boundary T K).substRow
        site.args).length + h]? = some effect ∧ Located r m fr fn i o v ch targets part effect := by
  simp only [writingPart, Bool.and_eq_true, Bool.not_eq_true'] at permitted
  obtain ⟨⟨⟨⟨⟨_, _⟩, clause⟩, ordinary⟩, written⟩, covers⟩ := permitted
  obtain ⟨x, ss, _, _, hx, nd, _, res, wr, lies, row⟩ := origin
  obtain ⟨ps, loc, y, arg, hl, held, pre⟩ := paths.operand part.argument x hx
  obtain ⟨d, en, declared, listed, name, spelling, writes, rfl⟩ := row clause
  have sub := ComparedAs.row (callee := actual) (args := site.args) (ch := ch) en listed
  obtain ⟨us, shapes, vals, resolved, cuts⟩ := paths.suffix _ _ _ part.argument ss loc sub
    (congrArg SRoot.refParam name) (by rw [name]; exact res) hl
  have passed := paths.chosenArg _ _ arg
  unfold Boundary.argument at arg
  obtain ⟨j, found, given⟩ := Option.bind_eq_some_iff.mp arg
  rw [← name] at passed found
  obtain ⟨h, chosen⟩ := List.getElem?_of_mem passed
  obtain ⟨rowIndex, index⟩ := List.getElem?_of_mem listed
  have cat := beq_iff_eq.mp (writes written)
  refine ⟨d, en, j, ps, h, rowIndex, declared, index, name, spelling, cat, found, given, chosen,
    covers, substitutedWrite_at index cat found given chosen, loc, x, y, ss, us, hx, hl, held, pre,
    nd, shapes, vals, resolved, cuts, fun w => ⟨(wr w).2, rfl⟩, ?_⟩
  exact lies.resolve_left (by simp [ordinary])

#print axioms supplied_write_source

end Kernel.CallProof
