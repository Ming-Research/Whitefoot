module

public import Whitefoot.ReadProgram.Origins
public import Whitefoot.ReadProgram.ViewBounds

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance storageEq : DecidableEq Ty := Ty.decEq

def storageQuestion : Query Ty → Bool
  | .ltLen .. | .leLen .. | .ltPageCount .. | .pageFilled .. | .variant .. => true
  | _ => false

def candidate (ps : Points) (b : Built) (o : Outer) (I : ChapterInput)
    (r : RecordBody) (part : ReadBodies.ReadBody Ty) (self : Boundary Ty RelClause) (fn j : Nat)
    (q : Query Ty) : Bool :=
  let prm := ps.code.base.params
  let c := srcCode prm (stateParams b o prm I) b.source
  let derive := localDerives b o prm I
  let states := statesOf c derive
  let heads := fun fn j => (ps.sourcePoint fn j).map fun pt => s!"L{pt.pos}"
  let atNode := fun fn j => (ps.sourcePoint fn j).bind fun pt => states.lookup (SPt.of pt)
  let facts := (ps.inputs b o I r part self fn).facts j
  prOfStates derive heads ps.bodies.prog atNode fn j q ||
    (atNode fn j).any fun st => (captureObligation I part j st facts q).any (derive st)

private theorem occurrence (ps : Points) (b : Built) (o : Outer) (I : ChapterInput)
    (r : RecordBody) (part : ReadBodies.ReadBody Ty) (self : Boundary Ty RelClause) (fn j : Nat)
    (q : Query Ty) (physical : storageQuestion q = true)
    (yes : (ps.inputs b o I r part self fn).raw j q = true) :
    let pr := candidate ps b o I r part self fn
    pr j q = true ∧ ArrivalValues.generated I.cells pr part.body j q = true := by
  cases q <;> first | contradiction | exact Bool.and_eq_true_iff.mp yes

/-- The occurrence check uses the candidate derivations before filtering.
It is independent of any valuation of a running frame. -/
theorem storage_occurrence {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) {i j : Nat} {q : Query Ty}
    (physical : storageQuestion q = true) (yes : (project g p).proves i j q = true) :
    let r := project g p
    ∃ (b : Body Ty) (candidate : Nat → Query Ty → Bool), r.calls.points.bodies.prog[i]? = some b ∧ candidate j q = true ∧
      ArrivalValues.generated r.input.cells candidate b j q = true := by
  let r := project g p
  have ord : q.isApart = false := by cases q <;> first | rfl | cases physical
  have pos : (r.calls.nodeStates (r.mapping.name i) j).pr q = true := by
    unfold Parallel.proves at yes
    cases h : (project g p).calls.functions.fn? ((project g p).mapping.name i) with
    | none => simp [h] at yes
    | some f =>
      rw [h] at yes
      cases q <;> first | exact yes | cases ord
  rcases nodeOrigin (calls_read ok) (r.mapping.name i) j with miss |
    ⟨_,f,recBody,part,self,k,name,record,_,idx,partAt,_,raw⟩
  · rw [miss.2 q] at pos
    contradiction
  obtain ⟨rfl,b,get⟩ := body_index ok name record idx
  obtain ⟨a,atIndex,lookup⟩ := part_lookup ok get
  rw [lookup] at partAt
  have eq : a = some part := partAt
  rw [eq] at atIndex
  have body := part_body (functions_read (calls_read ok)).2.1 atIndex
  rw [raw q] at pos
  dsimp only
  refine ⟨_,candidate r.calls.points r.built r.outer r.input recBody part self k,body,?_⟩
  exact occurrence r.calls.points r.built r.outer r.input recBody part self k j q physical
    (Bool.and_eq_true_iff.mp pos).2

end Kernel.ReadProgram
