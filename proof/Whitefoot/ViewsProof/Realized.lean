module

public import Whitefoot.ViewsProof.Consumed
public import Whitefoot.ViewsProof.Constants
public import Whitefoot.ViewsProof.Grounds
public import Whitefoot.ViewsProof.Overlap
public import Whitefoot.ViewsProof.Typed
public import Whitefoot.ViewsProof.Written
public import Whitefoot.ViewsStatements

/-!
# Two agreeing views of an accepted program realize it

The proofs of `ViewsStatements.lean`, each from the files beside this one.
-/

@[expose] public section


namespace Kernel

open ViewsProof

section
variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}
  {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

/-- These checks are independent of the choice of execution. -/
theorem ViewPremises.ownership_checks (h : ViewPremises tc pr bodies prog states vm)
    (calls : Accepted prog states) :
    programArgsApart tc pr bodies = true ∧ callsTyped tc bodies = true ∧
    tailArgsFromParams tc pr bodies = true ∧ rowsCover tc pr bodies = true ∧
    writesFromRows bodies = true ∧ refArgsApart tc pr bodies = true := by
  obtain ⟨inv, p, const2, reads⟩ := h.constArgs
  obtain ⟨_, copyAt, exchanges⟩ := h.exchanges
  have cl := clauses h.agree.program
  have typed := callsTyped_of_views h.agree calls h.read h.formations h.events
  exact ⟨programArgs_of_views h.agree h.calls typed exchanges, typed, tailArgs_of_views h.agree calls,
    rowsCover_of_views h.agree calls (constArgs_of_const2 const2 reads) typed h.parts h.constants,
    cl.writes, refArgs_of_views h.agree h.calls⟩

variable {C P : Type} [Code C P] [PointReading P] {c : C} {env : Env}
  {nodeOf : NodeMap P T} {val : Machine P → Frame P → Valuation} {m : Machine P}

/-- Both orders of the covering comparison at one machine. -/
def CutEntriesApartAt (c : C) (env : Env) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool)
    (bodies : OwnProgram T) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop :=
  ∀ s st f fn j b, OrderedFrame c env m s st f → nodeOf f.point = some (fn, j) → bodies[fn]? = some b →
    ∀ p q, pr fn j (.apart p q) = true → EntriesApartAt tc (pr fn j) b (val m f) m.store f.readAct p q ∧
      ((∃ k, p.root = .constant k) → EntriesApartAt tc (pr fn j) b (val m f) m.store f.readAct q p)

theorem ViewPremises.grounded_at (h : ViewPremises tc pr bodies prog states vm)
    (steps : NoneTaken m → RowsRealize c env tc pr bodies nodeOf val m)
    (selects : CutEntriesApartAt c env tc pr bodies nodeOf val m) :
    AnswersGroundedAt c env tc pr bodies nodeOf val m := by
  have cl := clauses h.agree.program
  intro s st f fn j run point p q answer
  obtain ⟨rest, frames⟩ := run.1.2.2.2.2.2
  have there : ∃ x, nodeAt? tc bodies pr fn j = some x := by
    rcases (steps run.2 s st f rest run.1 frames).2 with ⟨fn', j', at', ok, _⟩ | ⟨_, _, _, ends⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'))
      unfold frameRealizes frameRealizesAt at ok
      obtain ⟨x, found, _⟩ := (Option.any_eq_true _ _).mp ok
      exact ⟨x, found⟩
    · unfold MemberControl.ends at ends
      split at ends
      · simp only [MemberControl.resumes, Bool.and_eq_true, Option.isNone_iff_eq_none] at ends
        rw [point] at ends
        exact nomatch ends.1.1.1
      · cases ends
  obtain ⟨⟨x, st0, node⟩, at'⟩ := there
  obtain ⟨b, hb, _, hn, _⟩ := nodeAt?_some at'
  obtain ⟨g, v, hg, hv, _⟩ := view_exists cl.functions cl.numbered hb hn
  obtain ⟨one, two⟩ := selects s st f fn j b run point hb p q answer
  exact ⟨b, hb, apartGround_of_views h.agree h.rows hb hn hg hv answer one two⟩

end

#print axioms ViewPremises.ownership_checks
#print axioms ViewPremises.grounded_at

theorem viewsRealize : ViewsRealize := by
  intro C P T K _ _ _ _ _ c env tc pr bodies prog states vm nodeOf val own calls h rest
  obtain ⟨apart, typed, tails, cover, writes, refs⟩ := h.ownership_checks calls
  obtain ⟨formed, names, entry, takes, steps, selects, ⟨walks, values⟩, edges, cells⟩ := rest
  exact ⟨own, formed, apart, typed, tails, cover, writes, refs, names, entry, takes,
    fun m _ => ⟨steps m, h.grounded_at (steps m) (selects m)⟩,
    ⟨fun m _ => walks m, fun m _ => values m⟩, fun m m' src _ => edges m m' src, cells⟩

theorem viewsCoverWrites : ViewsCoverWrites := by
  intro C P T K _ _ _ _ _ R prog r vm agree runs projection real
  exact rowKind_of_views true agree runs projection real

theorem viewsCoverReads : ViewsCoverReads := by
  intro C P T K _ _ _ _ _ R prog r vm agree runs projection real
  exact rowKind_of_views false agree runs projection real

theorem viewsOverlapSound : ViewsOverlapSound := by
  intro C P T _ _ _ c env r m cells answers held
  exact resolvedOverlapAt cells answers held

end Kernel
