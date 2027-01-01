import Whitefoot.Attempts
import Whitefoot.OwnProofs.PlaceReads

/-! # The attempt and guard checks on main's access lists (#2121) -/

namespace Kernel.FrozenPremises

variable {Ty : Type}

def Plain (ss : List (SAccess Ty)) : Prop :=
  ∀ a ∈ ss, ∀ p i, a.subject ≠ some (.crossing p i)

@[local simp] theorem plain_nil : Plain ([] : List (SAccess Ty)) :=
  fun _ mem => (List.not_mem_nil mem).elim

@[local simp] theorem plain_cons (a : SAccess Ty) (ss : List (SAccess Ty)) :
    Plain (a :: ss) ↔ (∀ p i, a.subject ≠ some (.crossing p i)) ∧ Plain ss := by
  simp [Plain]

@[local simp] theorem plain_append (as bs : List (SAccess Ty)) :
    Plain (as ++ bs) ↔ Plain as ∧ Plain bs := by
  constructor
  · exact fun h => ⟨fun a m => h a (List.mem_append_left _ m),
      fun a m => h a (List.mem_append_right _ m)⟩
  · exact fun h a m => (List.mem_append.mp m).elim (h.1 a) (h.2 a)

@[local simp] theorem plain_if (b : Bool) (as : List (SAccess Ty)) :
    Plain (if b then as else []) ↔ (b = true → Plain as) := by
  cases b <;> simp

theorem symbols (b : Body Ty) (i : Sym) : Plain (symRead b i) := by
  unfold symRead
  split <;> simp

private theorem use_plain {a : SAccess Ty} {ss : List (SAccess Ty)} (mem : a ∈ ss)
    (h : Plain ss) : ∀ p i, a.subject ≠ some (.crossing p i) := h a mem

variable [DecidableEq Ty]

@[local simp] theorem keys (kw : ReadWidths) (b : Body Ty) (st : AState Ty) (i : Sym) :
    Plain (keyAccesses kw b st i) := by
  unfold keyAccesses
  split
  · refine (plain_cons _ _).mpr ⟨by simp, ?_⟩
    intro a mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    simp
  · exact plain_nil

theorem resolution (offset : Sym → List (SAccess Ty)) (kw : ReadWidths) (c : Ctx Ty)
    (st : AState Ty) (p : RPlace Ty) (ordinary : StepR.content ∉ p.steps)
    (child : ∀ i, Plain (offset i)) : Plain (resolveWith offset kw c st p) := by
  unfold resolveWith
  rcases written : writtenSteps c p with ⟨d, below⟩
  refine (plain_append _ _).mpr ⟨?_, ?_⟩
  · cases holderOf c p <;> cases p.root <;> simp
  · intro a mem
    obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp mem
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some step =>
      have ms : step ∈ p.steps :=
        PlaceReads.written_sub (c := c) (by rw [written]; exact List.mem_of_getElem? hs)
      refine use_plain inside ?_
      cases step with
      | content => exact (ordinary ms).elim
      | _ => simp [hs, child, wordRead]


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
    split
    · rename_i p i hit
      obtain ⟨a, get, subject⟩ := Option.bind_eq_some_iff.mp hit
      exact (plain a (List.mem_of_getElem? get) p i subject).elim
    · rfl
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
  cases h : row.attempt r <;> rfl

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
  cases t <;> rfl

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
    cases root : p.root <;> cases defn : (Access.defined { kind := .read, place := p } now holding) <;>
      cases get : now.get? p <;> rfl

#print axioms tests_eq
#print axioms attemptRealizes_eq

end Kernel.FrozenPremises
