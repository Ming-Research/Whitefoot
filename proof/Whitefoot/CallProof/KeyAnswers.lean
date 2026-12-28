import Whitefoot.CallProof.Answers
import Whitefoot.CallProof.RowApart
import Whitefoot.SiblingStatements

/-!
# Every answer at one machine, under each reading of a loop's key sets [OWN-7, EFF-5]

Chapter 7 asks its questions under every valuation that gives the identities
of a loop head's key sets values of its own (`KeyVals`). The row's answers are
proved under the run's own valuation (`Setting.coversAt`). A cover names a row's
or a contract's positions, and no such identity (`CoversUnkeyed`), so its
places are the same under each of those valuations and stay apart
(`Setting.rowsKeyed`), whatever the compared paths go on with.

`ordinaryAnswers` and `everyAnswer` join them with the state's answers at the
same machine (`StateAnswersAt`), through the map between the two chapters'
nodes (`NodesAlike`).
-/

namespace Kernel

variable {T K C P Q : Type}

/-- What chapter 9 answers at a node is what chapter 7 answers at a node that
stands for it: the clauses of `ViewsAgree` and `RunsAgree` that the answers at
a machine rest on. Each chapter's node of a placed point is found from the
other's. -/
structure NodesAlike [DecidableEq T] [TypeSys T] [ContractReads K] (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (prog : Prog T K) (r : Realization T P) (vm : ViewMap)
    (nodeOf : P → Option (Nat × Nat)) (val : Machine P → Frame P → Valuation) : Prop where
  site : ∀ pt k j, nodeOf pt = some (k, j) → r.site pt = some (vm.name k, vm.node k j)
  placed : ∀ pt fn i, r.site pt = some (fn, i) → ∃ k j, nodeOf pt = some (k, j)
  values : ∀ m f, r.val m f = val m f
  cells : ∀ k j, (r.states (vm.name k) (vm.node k j)).tc = tc
  answers : ∀ pt k j f q, nodeOf pt = some (k, j) → prog.fn? (vm.name k) = some f →
    pr k j q = ((r.states (vm.name k) (vm.node k j)).withRow f.boundary).pr q
  raw : ∀ k j p q, (r.states (vm.name k) (vm.node k j)).pr (.apart p q) = false

/-- The two views of a program and of its runs give it, where each placed
point is of a body chapter 7 has. -/
theorem NodesAlike.of_views [DecidableEq T] [TypeSys T] [ContractReads K] {tc : TypeCells T}
    {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T} {prog : Prog T K} {r : Realization T P}
    {vm : ViewMap} {nodeOf : P → Option (Nat × Nat)} {val : Machine P → Frame P → Valuation}
    (views : ViewsAgree tc pr bodies prog r.states vm) (runs : RunsAgree vm nodeOf r val)
    (listed : ∀ pt k j, nodeOf pt = some (k, j) → k < bodies.length) : NodesAlike tc pr prog r vm nodeOf val where
  site := runs.1
  placed := runs.2.1
  values := runs.2.2
  cells := views.cells
  answers pt k j f q node hf := views.answers k f (listed pt k j node) hf j q
  raw := views.raw

/-- Owed by the reading of a program (#762): no position of a cover at a
reference parameter is an identity of a loop head's key set. A row and a
contract name positions by value parameters and literals [EFF-1], and a head
names its key sets with a machine name (`Sym.keyed`). -/
def CoversUnkeyed [TypeSys T] [ContractReads K] (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ fn i f w c x ts, prog.fn? fn = some f → (w, c) ∈ comparedCovers f.boundary → c.root = .refParam x →
    (r.states fn i).resolve c = some (.path ⟨.refParam x, ts⟩) → (ts.flatMap StepR.syms).any Sym.keyed = false

/-- Owed by parts L8 and L9 (#2088): at each running frame of machine `m`, the
state's own answers hold under every valuation `KeyVals` allows. Whether two
places are apart is the row's to answer, so it is left out. -/
def StateAnswersAt [DecidableEq T] [Code C P] (c : C) (env : Env) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat)) (val : Machine P → Frame P → Valuation)
    (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (k j : Nat), RunningFrame c env m s st f →
    nodeOf f.point = some (k, j) → ∀ v, KeyVals (val m f) v → ∀ q, q.isApart = false → pr k j q = true →
      q.holds tc v m.store f.act = true

namespace CallProof

/-- Changing the opaque identities of a loop's key sets keeps the positions of
steps that name none. -/
theorem samePositionsOfKeys {val v : Valuation} {ts : List (StepR T)}
    (keys : KeyVals val v) (plain : (ts.flatMap StepR.syms).any Sym.keyed = false) :
    SamePositions v val ts ts := by
  refine List.map_congr_left fun s hs => List.map_congr_left fun i hi => keys i ?_
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp plain i (List.mem_flatMap.mpr ⟨s, hs, hi⟩))

variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {e : EntryCall T} {ms : Nat → Machine P} {p : Nat}

/-- A node's answers across parameters say the same of the store under every
valuation `KeyVals` allows. The covers' positions stay as they are. Those of the
compared paths may change. -/
theorem Setting.rowsKeyed (H : Setting prog c r env e ms p) (plain : CoversUnkeyed prog r) {v : Valuation}
    {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K}
    (running : RunningFrame c env (ms p) s st fr) (site : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (keys : KeyVals (r.val (ms p) fr) v) :
    RowApartOn (ParamKept (ms p) f.boundary) f.boundary (r.states fn i) v (ms p).store fr.act :=
  H.rowsUnder running site hf (covers_transfer (H.coversAt running site hf) rfl
    (fun w cv x ts mem root res => ⟨ts, res, rfl, samePositionsOfKeys keys (plain fn i f w cv x ts hf mem root res)⟩)
    fun _ _ _ _ _ _ hu => ⟨hu, fun _ _ => rfl, fun _ _ => rfl⟩)

section
variable {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {vm : ViewMap} {nodeOf : P → Option (Nat × Nat)}
  {val : Machine P → Frame P → Valuation}

/-- Every answer of chapter 7's node holds at a machine before any permission
was taken: the state's by itself, and the row's from the covers at the same
machine. -/
theorem everyAnswer (H : Setting prog c r env e ms p) (plain : CoversUnkeyed prog r) (ordered : NoneTaken (ms p))
    (alike : NodesAlike tc pr prog r vm nodeOf val) (state : StateAnswersAt c env tc pr nodeOf val (ms p)) :
    ProvesHoldsAt c env tc pr nodeOf val (ms p) := by
  intro s st f k j run node v keys q yes
  cases ap : q.isApart with
  | false =>
    rw [Query.answer_nonapart ap]
    exact state s st f k j run node v keys q ap yes
  | true =>
    cases q with
    | apart a b =>
      have site := alike.site _ _ _ node
      obtain ⟨_, g, _, at_, _⟩ := H.laid.began H.paths.selfTail H.run run site
      have row : rowApart g.boundary (r.states (vm.name k) (vm.node k j)) a b = true :=
        (alike.answers _ k j g (.apart a b) node at_.fn).symm.trans yes
      rw [← alike.values (ms p) f] at keys
      have holds := rowAnswer (H.rowsKeyed plain run site at_.fn keys)
        (fun _ _ _ _ => ⟨.inr ordered, .inr ordered⟩) row
      rwa [alike.cells k j] at holds
    | _ => cases ap

/-- Chapter 9's states answer truly at the same machine. None of them says that
two places are apart. -/
theorem ordinaryAnswers (H : Setting prog c r env e ms p) (alike : NodesAlike tc pr prog r vm nodeOf val)
    (state : StateAnswersAt c env tc pr nodeOf val (ms p)) : AnswersHoldAt c env r (ms p) := by
  intro s st fr fn i q run site yes
  obtain ⟨k, j, node⟩ := alike.placed _ _ _ site
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((alike.site _ _ _ node).symm.trans site))
  obtain ⟨_, g, _, at_, _⟩ := H.laid.began H.paths.selfTail H.run run site
  have no : q.isApart = false := by
    cases q with
    | apart a b => exact Bool.noConfusion ((alike.raw k j a b).symm.trans yes)
    | _ => rfl
  have asked : pr k j q = true := by
    rw [alike.answers _ k j g q node at_.fn]
    cases q with
    | apart a b => cases no
    | _ => exact yes
  have holds := state s st fr k j run node _ (KeyVals.refl _) q no asked
  rw [alike.cells, alike.values]
  exact holds

/-- `callsJudgedTruly`, of the judgment that permits a run launched there. -/
theorem launchesJudgedTruly {J : Judges Q} {R : RunReading P Q T}
    {m : Machine P} (answers : AnswersHoldAt c env r m) : LaunchesJudgedTrulyAt c env prog r J R m :=
  fun s st g _ _ _ fn i f _ _ _ run _ _ at_ _ sep =>
    ⟨((r.states fn i).withRow f.boundary).pr,
      fun q yes => ⟨yes, fun no => answers s st g fn i q run at_.site (own_answer no yes)⟩, sep⟩

end

end CallProof
end Kernel
