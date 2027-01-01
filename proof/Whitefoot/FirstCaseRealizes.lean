module

public import Whitefoot.FirstCaseWalk
public import Whitefoot.FirstCaseProof.Fixed
public import Whitefoot.OwnProofs.MemberConclusions

/-!
# The first case's generated code realizes its program

`firstCaseCode`, the code the construct table generates for
`tests/programs/bound_context_block_end.wf`, realizes the bodies chapter 7
judges the program by (`firstCaseBodies`) under every environment
(`firstCase_realizes`), and every machine an execution reaches meets the
premises of the statements about runs (`firstCase_premises`), part L4's
proved `ReleaseWalkOrder` among them (`firstCase_releaseWalkOrder`).

- `firstCase_walk` tests at each machine that the step of every running frame
  realizes its node, which `realizes_of_walk` (`WalkRealizes.lean`) turns into
  the step clause; safety and progress use the same walk of the same code.
  `firstCase_typedWalk`, the same walk with its path's creations, gives the
  facts of the machines passed (`runPremises_of_walk`).
- The premises on the program alone are kernel checks (`firstCase_static`,
  `firstCase_rebound`, `FirstCaseBodies.lean`).
- A walk compares the walk a creation carries at the created value only. That
  it is the derived walk of the shared type as a function comes from the
  parameters the rows read (`firstCase_walks`), and the type from the node the
  step realizes (`firstCase_creationsWalk`).
- The type property table is lawful (`firstCaseCells_lawful`).
-/

@[expose] public section


namespace Kernel

/-- The first case's type property table is lawful [TYPE-12]. -/
theorem firstCaseCells_lawful : LawfulCells firstCaseCells := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ => ⟨fun _ h => h, fun _ _ _ _ h => h⟩, fun _ _ => rfl,
    fun _ _ => rfl, fun _ h => False.elim (Bool.false_ne_true h), ?_, by decide, fun _ _ => ⟨rfl, rfl⟩,
    fun v => by simp [firstCaseCells]⟩
  intro t h
  refine ⟨?_, rfl⟩
  simp only [firstCaseCells, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with (rfl | rfl) | rfl <;> decide

/-- A step that creates an object and realizes its node ends the node with a
sharing. -/
theorem share_of_created {P Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation} {prog : OwnProgram Ty}
    {nodeOf : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {before : Nat → Option Store} {frames : List (Frame P)} {store : Store}
    {evs : List RowEvent} {k : ObjKind} {w : Owned → List ObjId} {v : Owned} {d : Place} {n : P}
    (h : stepRealizes tc val prog nodeOf pr fn j st act before frames (.ok store evs (.create k w v d n)) = true) :
    ∃ (b : Body Ty) (node : Node Ty) (x : String) (src : Src Ty) (t : Ty),
      prog[fn]? = some b ∧ b.nodes[j]? = some node ∧ node.evs.getLast? = some (.share x src t) := by
  unfold stepRealizes stepRealizesAt nodeAt? at h
  cases hb : prog[fn]? with
  | none => simp [hb] at h
  | some b =>
    simp only [hb] at h
    cases hs : ((analyzeBody tc (pr fn) b).pass.ins[j]?).bind id with
    | none => simp [hs] at h
    | some st0 =>
      cases hn : b.nodes[j]? with
      | none => simp [hs, hn] at h
      | some node =>
        simp only [hs, hn, Bool.and_eq_true] at h
        have acts := h.1.1
        unfold stepActs at acts
        have control := (Bool.and_eq_true_iff.mp acts).2
        unfold controlMatches at control
        dsimp only at control
        have last := (Bool.and_eq_true_iff.mp control).2
        split at last
        · rename_i x src t he
          exact ⟨b, node, x, src, t, rfl, hn, he⟩
        · cases last

/-- The types a program's nodes create shared objects with. -/
def OwnProgram.creationTypes {Ty : Type} (prog : OwnProgram Ty) : List Ty :=
  prog.flatMap fun b => b.nodes.filterMap fun node =>
    match node.evs.getLast? with
    | some (.share _ _ t) => some t
    | _ => none

/-- The one sharing of the first case is of a `u64`. -/
theorem firstCase_creationTypes : firstCaseBodies.creationTypes = ["u64"] := by
  decide +kernel

/-- Every creation of the first case carries the derived walk of the type its
node shares. -/
theorem firstCase_creationsWalk (env : Env) :
    CreationsWalkTheirType firstCaseCode env firstCaseCells firstCaseBodies firstCaseNodeOf := by
  intro m s st f store evs k w v d n ⟨run, _⟩ ok
  have hx := walk_live_node firstCase_walk (fun x h => (firstCaseNode_realized x h).1)
    (reaches_unordered run.1) run.2.1
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  obtain ⟨fn, j, hp, hstep⟩ := stepRealizes_of_creation ok
    (realizedAt_running firstCaseIns_eq (firstCaseNode_realized m hx).2.2 run frames)
  obtain ⟨b, node, x, src, t, hb, hn, he⟩ := share_of_created hstep
  have walk : w = firstCaseWalk :=
    own_execRow_finishes st.reach (sourceRowsFixed firstCaseCode (firstCase_walks _) f.point f.act) ok
  have ht : t ∈ firstCaseBodies.creationTypes :=
    List.mem_flatMap.mpr ⟨b, List.mem_of_getElem? hb,
      List.mem_filterMap.mpr ⟨node, List.mem_of_getElem? hn, by simp [he]⟩⟩
  rw [firstCase_creationTypes, List.mem_singleton] at ht
  subst ht
  exact ⟨"u64", NodeMap.creationType_of_share hp hb hn he k, walk⟩

/-- The program declares no named constant, so the start holds them all. -/
theorem firstCase_consts :
    constantsHeld firstCaseCells firstCaseBodies (Machine.start firstCaseCode : Machine SourcePt).store = true := by
  decide +kernel

/-- The code the construct table generates for the first case realizes the
program chapter 7 judges, under every environment. -/
def FirstCaseRealizes : Prop :=
  ∀ env, RealizesProgram firstCaseCode env firstCaseCells firstCaseNoFacts firstCaseBodies firstCaseNodeOf
    (fun _ _ => firstCaseValues)

theorem firstCase_realizes : FirstCaseRealizes := by
  intro env
  refine realizes_of_walk firstCase_static (by decide +kernel)
    (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel)) firstCase_creationsWalk firstCaseCells_lawful
    firstCase_rebound firstCaseIns_eq firstCase_walk firstCaseNode_realized ?_ env
  -- The program asks for no separation, so no answer needs a ground.
  intro m _ _ _ _ _ _ fn j _ p q h
  change false = true at h
  contradiction

/-- No type of the first case is a one-word cell's handle type. -/
theorem firstCase_wordless : ∀ t, firstCaseCells.namesWord t = false := by
  intro t
  have none_ : (firstCaseCells.object t).any (·.1 == .word) = false := by
    simp only [firstCaseCells]
    split
    · rfl
    · split <;> rfl
  rw [TypeCells.namesWord, none_, Bool.and_false]

/-- Every machine an execution of the first case's generated code reaches
meets the premises of the statements about runs. -/
theorem firstCase_premises (env : Env) (m : Machine SourcePt)
    (hr : Reaches firstCaseCode env (Machine.start firstCaseCode) m) :
    RunPremises firstCaseCode env firstCaseCells firstCaseNoFacts firstCaseBodies firstCaseNodeOf
      (fun _ _ => firstCaseValues) m :=
  runPremises_of_walk firstCase_realizes firstCaseIns_eq firstCase_typedWalk firstCaseNode_realized
    firstCaseNode_live (fun _ _ h => (Bool.and_eq_true_iff.mp h).1)
    (fun _ _ h => by simpa using (Bool.and_eq_true_iff.mp h).2) (fun _ _ _ => rfl) firstCase_consts
    (fun _ _ _ => FrozenContentsFit.of_no_handles fun t => by
      change firstCaseCells.frozenType t = none
      simp only [TypeCells.frozenType, firstCaseCells]
      by_cases h : (t == "Shared<u64>") = true
      · simp [h]
      · by_cases k : (t == "Shared<u8>") = true <;> simp [h, k])
    (fun _ x _ _ => wordsThere_of_wordless firstCase_wordless x) env m hr

/-- The first case's run, as the statements of part L4 take it. -/
def firstCaseRun (env : Env) : Realized SourceCodeK SourcePt String :=
  ⟨firstCaseCode, env, firstCaseCells, firstCaseNoFacts, firstCaseBodies, firstCaseNodeOf, fun _ _ => firstCaseValues⟩

/-- No execution of the first case launches a parallel group, and each of its
frames is read in its own activation. -/
theorem firstCase_memberFree (env : Env) : (firstCaseRun env).MemberFree := by
  have free : ∀ x, firstCaseNode x = true → envFree firstCaseCode x = true := fun x h => (firstCaseNode_realized x h).1
  refine Realized.memberFree_of_walk (R := firstCaseRun env) firstCase_walk free fun m reach st mem f frame => ?_
  have plain : f.point.caller = none := by
    rcases reaches_empty firstCase_walk free (reaches_unordered reach) with here | ⟨x, here, ended⟩
    · exact firstCaseNode_plain m (walk_reaches firstCase_walk here) st mem f frame
    · rw [(terminate_shape ended).2.2.1] at mem
      exact firstCaseNode_plain x (walk_reaches firstCase_walk here) st mem f frame
  exact (SourcePt.reading_plain plain).1 f.act

/-- `ReleaseWalkOrder` of the first case: at every machine an execution
reaches, under every environment, every object's walk is the derived walk of
a type, and every release a scope exit or a self-tail transfer makes applies the derived walk of the
type its node's release names to the value it releases. -/
theorem firstCase_releaseWalkOrder (env : Env) (m : Machine SourcePt)
    (hr : Reaches firstCaseCode env (Machine.start firstCaseCode) m) :
    (∀ o w, (o, w) ∈ m.walks → ∃ t, w = releaseWalk firstCaseCells t) ∧
    ∀ (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat), (firstCaseRun env).runs m st f fn j →
      ∀ (store : Store) (evs : List RowEvent) (ctl : Control SourcePt)
        (rel : List (Place × (Owned → List ObjId))),
        (firstCaseRun env).result m st f = .ok store evs ctl → ctl.exitReleases = some rel →
        ∀ (b : Body String) (node : Node String) (a : AState String), firstCaseBodies[fn]? = some b →
          b.nodes[j]? = some node → (firstCaseRun env).stateAt fn j = some a →
          ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
            ∃ l t, (nodeReleases (ctxAt firstCaseCells (firstCaseNoFacts fn) b j) a node.evs).1[k]? = some (l, t) ∧
              ∀ v, store.get? q = some (.owned v) → w v = releaseWalk firstCaseCells t v :=
  releaseWalkOrder SourceCodeK SourcePt String (firstCaseRun env) m (firstCase_premises env m hr)

end Kernel
