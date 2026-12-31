module

public import Whitefoot.SafetyProof.Start
public import Whitefoot.SafetyProof.CallPrefix
public import Whitefoot.ViewsProof.Constants

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The trusted base's condition on the supplied definitions, stated over the
reader's layout, is chapter 9's over the witness's realization, which takes
its points from that layout. -/
theorem suppliedCodeConfined (w : Witness R)
    (h : SuppliedConfined (R.started src start received) (R.functions src) (R.layout src)) :
    SuppliedCodeConfined (R.started src start received) (R.functions src) (w.realization src) := h

/-- The layout for one attempted call follows from the accepted calls,
the three code comparisons and confinement of supplied definitions. -/
theorem prefixLaid {permits : HostPermits} (w : Witness R)
    (base : R.TrustedBase permits src env start) (accepted : R.Accepts src) :
    letI := R.bodyTypes src
    let c := R.started src start base.entry.2.formed
    let r := w.realization src
    CallNodesRealized c (R.functions src) r → ControlCellsStructural c (R.functions src) r →
    MembersRealized c (R.functions src) r → CallProof.Laid (R.functions src) c r :=
  letI := R.bodyTypes src
  fun nodes structural members =>
    ⟨accepted.calls, nodes, structural, members, suppliedCodeConfined w base.supplied⟩

/-- Build the basis on that same layout and entry call. Of the two views
only their agreement and the CONST-2 comparison are needed here. -/
theorem prefixCallBasis {permits : HostPermits} (w : Witness R)
    (base : R.TrustedBase permits src env start) (accepted : R.Accepts src) (e : EntryCall R.BodyTy) :
    letI := R.bodyTypes src
    let c := R.started src start base.entry.2.formed
    let r := w.realization src
    let prog := R.functions src
    CallNodesRealized c prog r → ControlCellsStructural c prog r → MembersRealized c prog r →
    ViewsAgree (R.cells src) (R.answers src) (R.bodies src) prog r.states w.views →
    (∃ (inv : Inventory) (p : ConstProgram),
      judgeConst2 inv p = .accept ∧ ∀ x ∈ constWritesOf prog, x ∈ p.writes) →
    PathsResolveByStep prog r → (∀ fn j, LawfulCells (r.states fn j).tc) →
    (∀ f ∈ prog, f.boundary.NamesNoSummary) → EntryCallMade c prog r e →
    OpensOnlyWhereWaiting prog r → CoversUnkeyed prog r →
    RunsAgree w.views w.nodeOf.node r w.ownVal →
    (∀ pt k j, w.nodeOf pt = some (k, j) → k < (R.bodies src).length) →
    CallProof.CallBasis prog c r e (R.cells src) (R.answers src) w.views w.nodeOf.node w.ownVal :=
  letI := R.bodyTypes src
  fun nodes structural members agree constants paths cells written made opens unkeyed runs listed =>
  have ⟨_, _, ok, reads⟩ := constants
  ⟨prefixLaid w base accepted nodes structural members, ViewsProof.constArgs_of_const2 ok reads,
    paths, cells, written, siteCode_startArgsAreValues (R.code src), made, opens, unkeyed,
    NodesAlike.of_views agree runs listed⟩

end Kernel
