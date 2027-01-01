import Whitefoot.Attempts

/-! # The attempt and guard checks on main's access lists (#2121) -/

namespace Kernel.FrozenPremises

variable {Ty : Type}

def Plain (ss : List (SAccess Ty)) : Prop :=
  ∀ a ∈ ss, ∀ p i, a.subject ≠ some (.crossing p i)

variable [DecidableEq Ty]

theorem completed (c : Ctx Ty) (val : Valuation) (entry : Store)
    (before : Nat → Option Store) (act : ActId) (accs : List Access)
    {ss : List (SAccess Ty)} (plain : Plain ss) (attempt : Option Store) :
    completedCrossings c val entry before act accs ss attempt = true := by
  have cut : ∀ n now, crossingAt c val entry before act accs ss n now = true := by
    intro n now
    unfold crossingAt crossingUse
    split
    · rfl
    cases last : previousPlaced (ss.take n) with
    | none => rfl
    | some pair =>
      obtain ⟨a, k⟩ := pair
      have mem : (a, k) ∈ (ss.take n).zipIdx :=
        List.mem_reverse.mp (List.mem_of_find?_eq_some last)
      have safe := plain a (List.mem_of_mem_take
        (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem)))
      obtain ⟨kind, locs, target, place, subject⟩ := a
      cases subject with
      | none => rfl
      | some sub =>
        cases sub with
        | crossing p i => exact (safe p i rfl).elim
        | _ => rfl
  unfold completedCrossings
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ?_⟩
  · intro n _
    rw [cut, Bool.true_and]
    cases get : ss[n]? with
    | none => rfl
    | some a =>
      have safe := plain a (List.mem_of_getElem? get)
      simp only [Option.bind_some]
      cases h : a.subject with
      | none => rfl
      | some sub =>
        cases sub with
        | crossing p i => exact (safe p i h).elim
        | _ => rfl
  · cases attempt with
    | none => rfl
    | some now => exact cut _ _

theorem held (c : Ctx Ty) (val : Valuation) (entry : Store) (before : Nat → Option Store)
    (rt : Store → Root → Option Ty) (act : ActId) (evs : List RowEvent) (ss : List (SAccess Ty))
    (plain : Plain ss) :
    accessesHeld c val entry before rt act evs ss =
      accessesHeldFrom c val entry before rt act [] evs ss := by
  simp only [accessesHeld, completed _ _ _ _ _ _ plain, Bool.and_true]

theorem attemptRealizes_eq {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (r : StrandReach) (frames : List (Frame P)) (val : Valuation) (entry : Store) (act : ActId)
    (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty)
    (row : Row P) (now : Store) (acc : List RowEvent)
    (plain : Plain (nodeAccesses (keyWidths val) c st0 node.evs)) :
    attemptRealizes c prog nodeOf r frames val entry act before st0 node row now acc = (
      let accs := RowEvent.accesses acc
      let rt := stackRootTy prog nodeOf frames
      recordsFollow c.tc val entry act (nodeCaptures c val act before st0 node.evs) acc &&
        rowSourcesTo c prog val entry rt act before accs.length ⟨st0, 0, 0, []⟩ node.evs &&
        variantsHeldTo (keyWidths val) c before accs 0 0 st0 node.evs &&
        match row.attempt r with
        | .finish => true
        | .outside why => stuckOwner why != some .ownership
        | .access a value =>
          ((nodeAccesses (keyWidths val) c st0 node.evs)[accs.length]?).any fun sa =>
            (!a.claim || sa.isWord) && accessMatches c.tc val entry now act [a.place] a sa && accessHeld c val entry now (rt now) act acc a sa &&
              (value.all fun v =>
                (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)) &&
              (row.claimed r now).all fun v =>
                (nodeWriteAt (keyWidths val) c before accs 0 0 st0 node.evs accs.length).any (·.stores c.tc v)) := by
  simp only [attemptRealizes, completed _ _ _ _ _ _ plain, Bool.and_true]

theorem guardRealizes_eq {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (val : Valuation) (now : Store) (act : ActId) (st0 : AState Ty)
    (node : Node Ty) (t : Test) (acc : List Access)
    (plain : Plain (guardReads (keyWidths val) c st0 node)) :
    guardRealizes c prog nodeOf frames val now act st0 node t acc = (
      match t with
      | .read p _ =>
        let a : Access := { kind := .read, place := p }
        ((guardReads (keyWidths val) c st0 node)[acc.length]?).any fun sa =>
          accessMatches c.tc val now now act [p] a sa &&
            accessHeld c val now now (stackRootTy prog nodeOf frames now) act [] a sa
      | .outside why => stuckOwner why != some .ownership
      | .result _ => true) := by
  simp only [guardRealizes, completed _ _ _ _ _ _ plain, Bool.true_and]

def originalTests (holding : List ObjId) (check : Test → List Access → Bool) :
    Test → Store → List Access → Bool
  | .read p k, s, acc =>
    check (.read p k) acc &&
      let a : Access := { kind := .read, place := p }
      match p.root, a.defined s holding, s.get? p with
      | .word _, _, _ => true
      | _, true, some h => originalTests holding check (k h) s (acc ++ [a])
      | _, _, _ => true
  | .result _, _, _ => true
  | .outside why, _, acc => check (.outside why) acc

theorem tests_eq {P : Type} (c : Ctx Ty) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (frames : List (Frame P)) (val : Valuation) (now : Store) (act : ActId) (st0 : AState Ty)
    (node : Node Ty) (holding : List ObjId) (t : Test) (acc : List Access)
    (plain : Plain (guardReads (keyWidths val) c st0 node)) :
    t.attemptsAll holding (guardRealizes c prog nodeOf frames val now act st0 node) now acc =
      originalTests holding (fun t acc =>
        match t with
        | .read p _ =>
          let a : Access := { kind := .read, place := p }
          ((guardReads (keyWidths val) c st0 node)[acc.length]?).any fun sa =>
            accessMatches c.tc val now now act [p] a sa &&
              accessHeld c val now now (stackRootTy prog nodeOf frames now) act [] a sa
        | .outside why => stuckOwner why != some .ownership
        | .result _ => true) t now acc := by
  induction t generalizing acc with
  | result | outside =>
    simp only [Test.attemptsAll, originalTests, guardRealizes_eq _ _ _ _ _ _ _ _ _ _ _ plain]
  | read p k ih =>
    simp only [Test.attemptsAll, originalTests, guardRealizes_eq _ _ _ _ _ _ _ _ _ _ _ plain, ih]

#print axioms tests_eq
#print axioms attemptRealizes_eq

end Kernel.FrozenPremises
