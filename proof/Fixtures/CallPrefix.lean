import Fixtures.SiblingsApplied
import Whitefoot.SafetyProof.CallPrefix

/-!
# `callsStep` applied turn by turn

The step is applied to the two programs whose premises `ArgumentsApplied.lean`
and `SiblingsApplied.lean` prove.

In the first, `main` calls `f(v: &a[i], w: &a)`, `f` appends to `w` and returns.
Each turn from the start to the caller's next node takes its earlier turns and
its earlier machines from the conclusions already drawn (`replay`). The machine
of the call has its arguments judged apart, the machine after the append has the
answers of `f`'s row, and the machine after the return has the caller again.

In the second, `main` calls `h`, whose first node launches the execution's first
overlap. The step is applied at the machine about to make that launch, where no
permission has been taken.
-/

namespace ArgumentPathCases.CallPrefix

open Kernel Probe Probe.Calls Probe.Dedup
open Kernel.CallProof Kernel.PrefixInduction
open ArgumentPathCases.Applied (cells)

section
variable {T K C P Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C}
  {r : Realization T P} {env : Env} {e : EntryCall T} {ms : Nat → Machine P} {J : Judges Q} {R : RunReading P Q T}
  {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {vm : ViewMap} {nodeOf : P → Option (Nat × Nat)}
  {val : Machine P → Frame P → Valuation} {N : Nat}

omit [TypeSys T] [ContractReads K] in
/-- The provider only checked paths for the strand selected at this turn. -/
theorem incoming {sources : Nat → StepSource} (path : SelectedPrefix c env ms sources N)
    {j : Nat} (lt : j < N)
    (paths : ∀ s st g act gn k gf gb site callee, BeginsAt c env (ms j) s st g (ms (j + 1)) act →
      sources j = .strand s →
      AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
      boundaryOf prog site.callee = some callee →
      PassedPathsStand r (ms j) g gn k callee site.args (ms (j + 1)) act) :
    PassedOn c env prog r ms j := by
  intro s st g act gn k gf gb site callee begins
  exact paths s st g act gn k gf gb site callee begins (beginningSource path lt begins)

/-- The step at every turn up to `N`, in turn. The machines before a turn give
their facts from its earlier turns. -/
theorem replay (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms N) (ordered : NoneTaken (ms N))
    (arrive : ∀ n, n ≤ N → CallArrival prog c r J R env e tc pr nodeOf val ms n)
    : ∀ n, n ≤ N → CallsAt prog c r J R env e tc pr nodeOf val ms n := by
  obtain ⟨sources, path⟩ := SelectedPrefix.select run
  apply callsOnSelected B path ordered
  intro n le _
  exact selectArrival sources (arrive n le)

end

/-! ## The two chapters' nodes

A point of these programs is its function's number and its node's. -/

def nodesOf (layout : List (Pt × String × Nat)) (pt : Pt) : Option (Nat × Nat) := (siteIn layout pt).map fun _ => pt

def viewMap (name : Nat → String) : ViewMap := ⟨name, fun _ j => j⟩

/-- A node's answers with its function's row, as chapter 7 asks them. -/
def answersOf (prog : Prog FTy Clause) (real : Realization FTy Pt) (name : Nat → String) (k j : Nat) (q : Query FTy) :
    Bool :=
  match prog.fn? (name k) with
  | some f => ((real.states (name k) j).withRow f.boundary).pr q
  | none => false

section
variable {prog : Prog FTy Clause} {real : Realization FTy Pt} {layout : List (Pt × String × Nat)} {name : Nat → String}

theorem answersOf_fn {k : Nat} {f : Fn FTy Clause} (hf : prog.fn? (name k) = some f) (j : Nat) (q : Query FTy) :
    answersOf prog real name k j q = ((real.states (name k) j).withRow f.boundary).pr q := by
  unfold answersOf
  split
  · rename_i g hg
    cases hf.symm.trans hg
    rfl
  · rename_i no
    cases hf.symm.trans no

theorem answersOf_own {k j : Nat} {q : Query FTy} (ordinary : q.isApart = false)
    (yes : answersOf prog real name k j q = true) : (real.states (name k) j).pr q = true := by
  unfold answersOf at yes
  split at yes
  · cases q with
    | apart a b => cases ordinary
    | _ => exact yes
  · cases yes

theorem site_of (places : ∀ x ∈ layout, siteIn layout x.1 = some (name x.1.1, x.1.2)) {pt : Pt} {k j : Nat}
    (node : nodesOf layout pt = some (k, j)) : siteIn layout pt = some (name k, j) := by
  have node : (siteIn layout pt).map (fun _ => pt) = some (k, j) := node
  cases here : siteIn layout pt with
  | none =>
    rw [here] at node
    cases node
  | some y =>
    rw [here] at node
    obtain rfl : pt = (k, j) := Option.some.inj node
    exact here.symm.trans (places _ (siteIn_mem layout _ y here))

theorem alike_of (site : ∀ pt, real.site pt = siteIn layout pt)
    (places : ∀ x ∈ layout, siteIn layout x.1 = some (name x.1.1, x.1.2))
    (same : ∀ fn i, (real.states fn i).tc = cells) (raw : ∀ fn i p q, (real.states fn i).pr (.apart p q) = false) :
    NodesAlike cells (answersOf prog real name) prog real (viewMap name) (nodesOf layout) real.val where
  site pt _ _ node := (site pt).trans (site_of places node)
  placed pt fn i at_ := by
    refine ⟨pt.1, pt.2, ?_⟩
    show (siteIn layout pt).map (fun _ => pt) = some pt
    rw [(site pt).symm.trans at_]
    rfl
  values _ _ := rfl
  cells _ _ := same _ _
  answers _ _ j _ q _ hf := answersOf_fn hf j q
  raw k j p q := raw (name k) j p q

theorem unkeyed_of (resolve : ∀ fn i, (real.states fn i).resolve = exact)
    (plain : ∀ f ∈ prog, ∀ x ∈ comparedCovers f.boundary,
      ((x.2.steps.map placed).flatMap StepR.syms).any Sym.keyed = false) : CoversUnkeyed prog real := by
  intro fn i f w cv x ts hf mem _ res
  rw [resolve fn i] at res
  have steps : ts = cv.steps.map placed := congrArg (fun l : Loc FTy => l.known.steps) (exact_some res).2
  rw [steps]
  exact plain f (List.mem_of_find?_eq_some hf) (w, cv) mem

/-- An ordinary index below a window's length stays so under another reading of
the key sets. -/
theorem below_under {v val : Valuation} {st : Store} {act : ActId} {i : Sym} {root : SRoot} (keys : v i = val i)
    (holds : (Query.ltLen i ⟨root, []⟩).holds cells val st act = true) :
    (Query.ltLen i ⟨root, []⟩).holds cells v st act = true := by
  have length : lenOf cells v st act ⟨root, []⟩ = lenOf cells val st act ⟨root, []⟩ := rfl
  show (match lenOf cells v st act ⟨root, []⟩ with
    | some n => decide (v i < n)
    | none => false) = true
  rw [length, keys]
  exact holds

/-- The states' own answers, where each says that `i` is below a window's
length. -/
theorem stateAnswers {c : Rows} {env : Env} {m : Machine Pt} (site : ∀ pt, real.site pt = siteIn layout pt)
    (places : ∀ x ∈ layout, siteIn layout x.1 = some (name x.1.1, x.1.2))
    (same : ∀ fn i, (real.states fn i).tc = cells)
    (form : ∀ fn i q, (real.states fn i).pr q = true → ∃ root, q = .ltLen (symIx "i") ⟨root, []⟩)
    (answers : AnswersHoldAt c env real m) :
    StateAnswersAt c env cells (answersOf prog real name) (nodesOf layout) real.val m := by
  intro s st f k j run node v keys q ordinary yes
  have own := answersOf_own ordinary yes
  have holds := answers s st f (name k) j q run ((site _).trans (site_of places node)) own
  rw [same] at holds
  obtain ⟨root, rfl⟩ := form _ _ _ own
  exact below_under (keys _ rfl) holds

end

/-- A reading of the key sets that gives a loop head's identity another value
than the run's own. -/
def changedKeys : Valuation := fun i => if i.keyed then 4 else 3

/-- An identity a loop head gives a key set of a reference `r`. -/
def headKey : Sym := .header 0 "$keys" (.binding "r") [] 0

#guard changedKeys headKey == 4
#guard changedKeys (symIx "i") == 3

theorem changed : KeyVals (fun _ => 3) changedKeys := by
  intro i plain
  show (if i.keyed = true then 4 else 3) = 3
  rw [plain]
  rfl

end ArgumentPathCases.CallPrefix

/-! ## A call and its return -/

namespace ArgumentPathCases.Applied

open Kernel Probe Probe.Calls Probe.Dedup Probe.CallPlaces
open ArgumentPathCases.CallPrefix

def fnName (k : Nat) : String := if k = 0 then "main" else "f"

theorem point_names : ∀ x ∈ layout, siteIn layout x.1 = some (fnName x.1.1, x.1.2) := by decide +kernel

theorem own_form (fn : String) (i : Nat) (q : Query FTy) (yes : (real.states fn i).pr q = true) :
    ∃ root, q = .ltLen (symIx "i") ⟨root, []⟩ := by
  have yes : (fn == "main" && i == 1 && q == .ltLen (symIx "i") ⟨.binding "a", []⟩) = true := yes
  exact ⟨_, eq_of_beq (Bool.and_eq_true_iff.mp yes).2⟩

theorem basis (twice : Bool) : CallProof.CallBasis prog (code twice) real entryCall cells (answersOf prog real fnName)
    (viewMap fnName) (nodesOf layout) real.val where
  laid := ⟨accepted, (realizes twice).1, structural twice, members twice, supplied twice⟩
  consts := consts
  paths := resolved
  cells _ _ := lawful
  written := no_summary
  values := values twice
  made := made twice
  opens := (runs_read twice (Nat.le_refl 5)).opens
  unkeyed := unkeyed_of (fun _ _ => rfl) (by decide +kernel)
  alike := alike_of (fun _ => rfl) point_names (fun _ _ => rfl) fun fn i p q => Bool.eq_false_iff.mpr fun yes => by
    obtain ⟨_, no⟩ := own_form fn i _ yes
    cases no

theorem arrival (twice : Bool) {n : Nat} (le : n ≤ 5) : CallProof.CallArrival prog (code twice) real judge
    Applied.reading {} entryCall cells (answersOf prog real fnName) (nodesOf layout) real.val (ms twice) n where
  rows := stay_local twice le
  refs := references twice le
  passed j eq := CallProof.passedOn (run_to twice) (passed_stand twice _) j (by omega)
  states := states_held twice n le
  opened := states_apart twice _
  changes q e := changes twice q (by omega)
  formed := frames_held twice n (Nat.lt_succ_of_le le)
  positions := CallProof.positionsOn (run_to twice) le (positions_kept twice _)
  viewed _ _ _ _ _ _ _ _ _ _ _ _ taken := by cases taken
  separates _ _ _ _ _ _ _ _ taken := by cases taken
  permitted _ _ _ _ _ _ taken := by cases taken
  answers := stateAnswers (fun _ => rfl) point_names (fun _ _ => rfl) own_form (answers twice _)

/-- Every turn from the start to the caller's next node. -/
theorem turns (twice : Bool) : ∀ n, n ≤ 5 → CallProof.CallsAt prog (code twice) real judge Applied.reading {}
    entryCall cells (answersOf prog real fnName) (nodesOf layout) real.val (ms twice) n :=
  replay (basis twice) (run_to twice) (in_order twice (Nat.le_refl 5)) (fun _ le => arrival twice le)

/-- The first turn, whose paths come from the call that starts the execution,
and the caller's next node after the return. -/
example (twice : Bool) : CallProof.PathsKept prog (code twice) real {} entryCall (ms twice) 0 ∧
    CallProof.PathsKept prog (code twice) real {} entryCall (ms twice) 5 :=
  ⟨(turns twice 0 (by decide)).paths, (turns twice 5 (by decide)).paths⟩

/-- A check that every path passes holds of a call whose places resolve to paths. -/
private theorem path_checks {view : OverlapAt FTy} (same : view.resolve = exact) {test : Loc FTy → Bool}
    (paths : ∀ p, test (.path p) = true) (site : CallSite) (callee : Boundary FTy Clause) :
    writtenCallChecks view test site callee = true := by
  have each : ∀ a, (view.resolve a).all test = true := by
    intro a
    cases found : view.resolve a with
    | none => rfl
    | some l =>
      rw [same] at found
      rw [(exact_some found).2]
      exact paths _
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun e _ => ?_, List.all_eq_true.mpr fun e _ => ?_⟩
  · exact Bool.or_eq_true_iff.mpr (.inr (each _))
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    split
    · exact List.all_eq_true.mpr fun a _ => each a
    · rfl

theorem routes (twice : Bool) : CallProof.CheckedRoutes prog (code twice) real {} entryCall (ms twice) 1 where
  entry := by
    intro fn f b _ at_
    have here : real.site (Code.entry (code twice) : Pt) = some ("main", 0) := by cases twice <;> decide +kernel
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans at_.site))
    obtain rfl := Option.some.inj (main_fn.symm.trans at_.fn)
    decide +kernel
  call := by
    intro j _ s st g gn k gf gb site callee _ at_ node resolved
    have agree : writtenRoutesAgree prog real.states = true := by decide +kernel
    exact Bool.and_eq_true_iff.mpr ⟨CallProof.static_routes agree at_.fn at_.body node resolved,
      path_checks rfl (fun _ => rfl) site callee⟩

/-- The same turn supplies the path judgment before any argument bindings are passed. -/
example (twice : Bool) : ComparedPathsApart real (ms twice 1) (head (ms twice 1)) "main" 1 callsDirect
    fFn.boundary := by
  obtain ⟨st, run⟩ := running (twice := twice) (k := 1) (by cases twice <;> decide +kernel)
  have at_ : AtNode prog real (head (ms twice 1)).point "main" 1 mainFn mainBody :=
    ⟨by rw [head_call]; rfl, main_fn, rfl⟩
  exact (turns twice 1 (by decide)).comparedPathsApart (basis twice) (routes twice)
    (fun _ _ _ _ _ _ _ _ l _ _ _ _ _ res => by
      rw [(exact_some res).2]
      rfl) run at_ rfl f_boundary

/-- The arguments of the call are apart in the store the call is made in. -/
theorem call_apart (twice : Bool) : ArgumentsApart real (ms twice 1) (head (ms twice 1)) "main" 1 callsDirect
    fFn.boundary (args ([], 0)) := by
  obtain ⟨st, run⟩ := running (twice := twice) (k := 1) (by cases twice <;> decide +kernel)
  have at_ : AtNode prog real (head (ms twice 1)).point "main" 1 mainFn mainBody :=
    ⟨by rw [head_call]; rfl, main_fn, rfl⟩
  have ran : execRow st.reach (Code.rowAt (code twice) (head (ms twice 1)).point (head (ms twice 1)).act)
      (ms twice 1).store [] = .ok (ms twice 1).store [] (.call (1, 0) (args ([], 0)) [] (0, 2)) := by
    rw [head_call, head_act]
    rfl
  exact (turns twice 1 (by decide)).argumentsApart (basis twice) (routes twice) ((realizes twice).2.2 _)
    (fun _ _ _ _ _ _ _ _ l _ _ _ _ _ res => by
      rw [(exact_some res).2]
      rfl) run at_ rfl f_boundary ran rfl

/-! ### The callee after the append -/

theorem callee_site (twice : Bool) : nodesOf layout (head (ms twice 3)).point = some (1, 1) := by
  cases twice <;> decide +kernel

/-- `f`'s question whether the element and the window's length are apart. -/
def elementQuery : Query FTy := .apart ⟨.refParam "v", []⟩ ⟨.refParam "w", [.measure Layout.len]⟩

/-- The same question about a place below the element that a loop head's
identity names. -/
def keyQuery : Query FTy := .apart ⟨.refParam "v", [.index .u64 headKey]⟩ ⟨.refParam "w", [.measure Layout.len]⟩

theorem element_asked : answersOf prog real fnName 1 1 elementQuery = true := by decide +kernel
theorem key_asked : answersOf prog real fnName 1 1 keyQuery = true := by decide +kernel

theorem all_changed (m : Machine Pt) (f : Frame Pt) : KeyVals (real.val m f) changedKeys := changed

/-- Each answer of the node at the head of the strand holds under a reading that
moves the loop heads' identities. The turn stays a variable, so that no machine
is computed here. -/
theorem answers_at (twice : Bool) {n k j : Nat} (le : n ≤ 5) (here : live (ms twice n) = true)
    (site : nodesOf layout (head (ms twice n)).point = some (k, j)) (q : Query FTy)
    (yes : answersOf prog real fnName k j q = true) :
    q.answerHolds cells changedKeys (ms twice n).store (head (ms twice n)).act = true := by
  obtain ⟨st, run⟩ := running here
  exact (turns twice n le).proves [] st (head (ms twice n)) k j run site changedKeys (all_changed _ _) q yes

theorem callee_live (twice : Bool) : live (ms twice 3) = true := by cases twice <;> decide +kernel

/-- After the append `f`'s two answers hold under that reading. -/
example (twice : Bool) : elementQuery.answerHolds cells changedKeys (ms twice 3).store (head (ms twice 3)).act = true :=
  answers_at twice (by decide) (callee_live twice) (callee_site twice) elementQuery element_asked

example (twice : Bool) : keyQuery.answerHolds cells changedKeys (ms twice 3).store (head (ms twice 3)).act = true :=
  answers_at twice (by decide) (callee_live twice) (callee_site twice) keyQuery key_asked

/-- `w`'s two entries: the length, and the next slot. -/
def lenSteps : List (StepR FTy) := [RStep.measure "len"].map placed
def nextSteps : List (StepR FTy) := [RStep.part .next].map placed

theorem own_pair : (real.states "f" 1).OwnEntries fFn.boundary "w" true true lenSteps nextSteps :=
  ⟨ent .writes "w" [.measure "len"], .tail _ (.head _), ent .writes "w" [.part .next], .tail _ (.tail _ (.head _)),
    rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel,
    exact_of (p := par "w" [.measure "len"]) (by decide +kernel),
    exact_of (p := par "w" [.part .next]) (by decide +kernel)⟩

/-- Whether a selection is the range of these places at this base. -/
def isElems : Option Sel → RunBase → List Place → Bool
  | some (.elems b es), base, places => b == base && es == places
  | _, _, _ => false

theorem elems_of {o : Option Sel} {base : RunBase} {places : List Place} (h : isElems o base places = true) :
    o = some (.elems base places) := by
  unfold isElems at h
  split at h
  · obtain ⟨b, es⟩ := Bool.and_eq_true_iff.mp h
    rw [eq_of_beq b, eq_of_beq es]
  · cases h

/-- Both writes come from `w`. After one append its next slot is slot 5. -/
example : ((v ([], 0) "a").below [Layout.len]).overlaps (slot 5) = false := by
  obtain ⟨st, run⟩ := running (twice := false) (k := 3) (by decide +kernel)
  have own := (turns false 3 (by decide)).rows.own [] st _ "f" 1 fFn run (by decide +kernel) f_fn
  have length : (⟨.refParam "w", lenSteps⟩ : RPlace FTy).Stands cells (fun _ => 3) (ms false 3).store
      (head (ms false 3)).act (.one ((v ([], 0) "a").below [Layout.len])) :=
    ⟨by decide +kernel, Entry.one_of (by decide +kernel)⟩
  have next : (⟨.refParam "w", nextSteps⟩ : RPlace FTy).Stands cells (fun _ => 3) (ms false 3).store
      (head (ms false 3)).act (.elems (v ([], 0) "a").run [slot 5]) :=
    ⟨by decide +kernel, elems_of (by decide +kernel)⟩
  exact (own "w" true true _ _ own_pair rfl _ (.inl length) _ (List.mem_singleton_self _)).1 _ (.inl next) _
    (List.mem_singleton_self _)

/-- Two entries of one parameter that EFF-5 compares, whose positions `i` and
`j` have one value here. -/
def oneSlot : Boundary FTy Clause := bnd [refP "w"] [ent .writes "w" [.index "i"], ent .writes "w" [.index "j"]]

theorem slot_pair : (real.states "f" 1).OwnEntries oneSlot "w" true true ([RStep.index "i"].map placed)
    ([RStep.index "j"].map placed) :=
  ⟨ent .writes "w" [.index "i"], .head _, ent .writes "w" [.index "j"], .tail _ (.head _),
    rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel,
    exact_of (p := par "w" [.index "i"]) (by decide +kernel),
    exact_of (p := par "w" [.index "j"]) (by decide +kernel)⟩

/-- The conclusion refuses them: both select slot 3. -/
example : ¬ OwnEntriesApart oneSlot (real.states "f" 1) (fun _ => 3) (ms false 3).store ([], 1) := by
  intro own
  have left : (⟨.refParam "w", [RStep.index "i"].map placed⟩ : RPlace FTy).Stands cells (fun _ => 3) (ms false 3).store
      ([], 1) (.one (slot 3)) := ⟨by decide +kernel, Entry.one_of (by decide +kernel)⟩
  have right : (⟨.refParam "w", [RStep.index "j"].map placed⟩ : RPlace FTy).Stands cells (fun _ => 3) (ms false 3).store
      ([], 1) (.one (slot 3)) := ⟨by decide +kernel, Entry.one_of (by decide +kernel)⟩
  have no := (own "w" true true _ _ slot_pair rfl _ (.inl left) _ (List.mem_singleton_self _)).1 _ (.inl right) _
    (List.mem_singleton_self _)
  have yes : (slot 3).overlaps (slot 3) = true := by decide +kernel
  exact Bool.noConfusion (no.symm.trans yes)

end ArgumentPathCases.Applied

/-! ## The machine about to take the first permission -/

namespace ArgumentPathCases.SiblingsApplied

open Kernel Probe Probe.Calls Probe.Dedup Probe.CallPlaces Probe.MemberEnds
open Probe.Concurrency (takeAll)
open ArgumentPathCases.Applied (cells lawful)
open ArgumentPathCases.CallPrefix

def fnName (k : Nat) : String := if k = 0 then "main" else if k = 1 then "h" else "f"

theorem point_names : ∀ x ∈ layout, siteIn layout x.1 = some (fnName x.1.1, x.1.2) := by decide +kernel

theorem own_form (fn : String) (i : Nat) (q : Query FTy) (yes : (real.states fn i).pr q = true) :
    ∃ root, q = .ltLen (symIx "i") ⟨root, []⟩ := by
  have yes : (fn == "h" && (i == 0 || i == 1) && q == below) = true := yes
  exact ⟨_, eq_of_beq (Bool.and_eq_true_iff.mp yes).2⟩

theorem basis : CallProof.CallBasis prog code real entryCall cells (answersOf prog real fnName) (viewMap fnName)
    (nodesOf layout) real.val where
  laid := ⟨accepted, realizes.1, structural, members, supplied⟩
  consts := consts
  paths := resolved
  cells _ _ := lawful
  written := no_summary
  values := values
  made := made
  opens := runs_read.opens
  unkeyed := unkeyed_of (fun _ _ => rfl) (by decide +kernel)
  alike := alike_of (fun _ => rfl) point_names (fun _ _ => rfl) fun fn i p q => Bool.eq_false_iff.mpr fun yes => by
    obtain ⟨_, no⟩ := own_form fn i _ yes
    cases no

theorem arrives (m : Machine Pt) : PassedPathsArriveAt code takeAll prog real m :=
  fun m₀ s st g act gn k gf gb site callee begins =>
    passed_stand m m₀ s st g m act gn k gf gb site callee begins (.refl _)

theorem arrival {n : Nat} (le : n ≤ 2) : CallProof.CallArrival prog code real judge launchReading takeAll entryCall
    cells (answersOf prog real fnName) (nodesOf layout) real.val ms n where
  rows := stay_local _
  refs := references.before (by omega)
  passed j _ s st g act gn k gf gb site callee := arrives _ _ s st g act gn k gf gb site callee
  states := states_held n (by omega)
  opened := states_apart _
  changes q e := changes q (by omega)
  formed := frames_held n (by omega)
  positions := CallProof.positionsOn run_to (by omega) (positions_kept _)
  viewed := runs_read.viewed n (by omega)
  separates _ _ g _ _ _ _ _ _ := separates g.point
  permitted _ g _ _ _ _ _ := permits g.point
  answers := stateAnswers (fun _ => rfl) point_names (fun _ _ => rfl) own_form (answers _)

theorem none_yet : NoneTaken (ms 2) := by
  have empty : (ms 2).members = [] := by decide +kernel
  intro x hx
  rw [empty] at hx
  cases hx

/-- The start, the call of `h`, and `h` about to launch. Earlier judgments
come from this sequence alone. -/
theorem turns : ∀ n, n ≤ 2 → CallProof.CallsAt prog code real judge launchReading takeAll entryCall cells
    (answersOf prog real fnName) (nodesOf layout) real.val ms n :=
  replay basis (run_to.before (by decide)) none_yet (fun _ le => arrival le)

-- The next step takes the permission.
#guard (ms 3).members.any fun x => x.2.taken

/-- The rows and the judgment of the launch are true at the machine that makes
it. -/
example : CallProof.RowsAt code takeAll prog real (ms 2) ∧
    LaunchesJudgedTrulyAt code takeAll prog real judge launchReading (ms 2) :=
  ⟨(turns 2 (Nat.le_refl 2)).rows, (turns 2 (Nat.le_refl 2)).launches⟩

/-- Even when the new turn takes the first permission, its arbitrary
choice leaves the earlier calls provable from the old conclusions. -/
theorem extendTurns (choice : Frame Pt → Valuation) :
    ∃ v, (∀ j ≤ 2, v (ms j) = real.val (ms j)) ∧ v (ms 3) = choice ∧
      ∀ j ≤ 2, CallProof.CallsAt prog code { real with val := v } judge launchReading takeAll entryCall
        cells (answersOf prog real fnName) (nodesOf layout) v ms j := by
  obtain ⟨sources, path⟩ := SelectedPrefix.select run_to
  exact CallProof.callsAfterExtension basis (path.cut (k := 3) (by decide)) none_yet turns choice

end ArgumentPathCases.SiblingsApplied

#print axioms ArgumentPathCases.Applied.call_apart
#print axioms ArgumentPathCases.SiblingsApplied.turns
#print axioms Kernel.CallProof.callsOnPrefixes
#print axioms Kernel.CallProof.callsOnSelected
#print axioms Kernel.CallProof.SelectedCallArrival.replaceValues
#print axioms Kernel.CallProof.callsWithValues
#print axioms ArgumentPathCases.SiblingsApplied.extendTurns
