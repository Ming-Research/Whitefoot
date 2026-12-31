module

public import Whitefoot.SafetyProof.LaunchInputs
public import Whitefoot.SafetyProof.LaunchHomes
public import Whitefoot.DescribeProof.MemberFrames
public import Whitefoot.StopStatements
public import Whitefoot.Attempts
public import Whitefoot.CallProof.Forwarding
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.OwnProofs.ExitOthers

/-!
# A preparation on the prefix that reached it

The reads before an ordered launch find a value under every name the members
use [PAR-1]. Nothing here is asked of a source reading: the redirection is
empty because no launch of the prefix was taken, the activation of each name
stands because the member ledger says so, and each name has a value because no
strand of such a prefix stops for a reason of chapter 7. It holds before the
first launch and after any number of ordered ones.
-/

@[expose] public section


namespace Kernel.MemberEntry

variable {r : StrandReach} {s : Store} {home : String → ActId}

/-- A read of a list of names that does not stop for a reason of chapter 7 found
a value under each. -/
theorem values_of_run (straight : r.redirect = []) {k : List (String × Held) → Row SourcePt}
    {names : List String} {seen : List (String × Held)} {acc : List RowEvent} {res : RowResult SourcePt}
    (ran : execRow r (readRefs home names seen k) s acc = res)
    (fine : ∀ why, res = .stuck why → stuckOwner why ≠ some .ownership) :
    ∀ x ∈ names, ∃ v, s.root? (.binding (home x) x) = some v := by
  induction names generalizing seen acc with
  | nil => exact fun x mem => nomatch mem
  | cons n names ih =>
    simp only [readRefs, execRow] at ran
    split at ran
    · rename_i v _ get
      intro x mem
      rcases List.mem_cons.mp mem with eq | later
      · subst eq
        rw [straight] at get
        exact ⟨v, get⟩
      · exact ih ran x later
    · exact (fine _ ran.symm (by decide +kernel)).elim

/-- The row at a point that prepares names reads each at its home and saves them
for the launch. -/
theorem preparation_row {c : SiteCode} {pt : SourcePt} {act : ActId} {names : List String}
    (prepares : c.preparationNames pt = some names) :
    ∃ site f, c.siteAt pt = some site ∧ c.base.source.fn? site.fn = some f ∧
      names = usedRefs f site.positions ∧
      c.rowAt pt act = readRefs (homeIn pt.inside act) names [] fun refs =>
        .finish (.goto { pt with caller := some (.launch none refs pt.inside) }) := by
  cases at_ : c.siteAt pt with
  | none => simp [SiteCode.preparationNames, at_] at prepares
  | some site =>
    cases fn_ : c.base.source.fn? site.fn with
    | none => simp [SiteCode.preparationNames, at_, fn_] at prepares
    | some f =>
      cases form : site.form with
      | run =>
        cases reads : site.ready f pt with
        | true => simp [SiteCode.preparationNames, at_, fn_, form, reads] at prepares
        | false =>
          have eq : usedRefs f site.positions = names := by
            simpa [SiteCode.preparationNames, at_, fn_, form, reads] using prepares
          subst eq
          refine ⟨site, f, rfl, fn_, rfl, ?_⟩
          simp only [SiteCode.rowAt, at_, siteRow, fn_, form, reads, Bool.false_eq_true, ↓reduceIte]
      | loop => simp [SiteCode.preparationNames, at_, fn_, form] at prepares
      | certified => simp [SiteCode.preparationNames, at_, fn_, form] at prepares

/-- At every preparation an ordered prefix reaches, nothing is redirected, and
each name has a standing home and a value there, whether or not what it refers to
still stands. `room` says that the strand may take its step. -/
theorem orderedValues {b : Started SiteCode} {env : Env} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs b ty) (owned : OwnershipStopsIn b env NoneTaken)
    {ms : Nat → Machine SourcePt} {n : Nat} {id : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo b env ms n) (frame : OrderedFrame b env (ms n) id st f)
    (room : (ms n).exhausted env = false) {names : List String}
    (prepares : b.code.preparationNames f.point = some names) :
    st.reach.redirect = [] ∧
      (∀ x, homeIn f.point.inside f.act x ∈ (ms n).store.acts) ∧
      ∀ x ∈ names, ∃ v, (ms n).store.root? (.binding (homeIn f.point.inside f.act x) x) = some v := by
  obtain ⟨⟨reach, live, found, pending, mode, callers, frames⟩, none_⟩ := frame
  have mem : st ∈ (ms n).strands := List.mem_of_find?_eq_some found
  have good := DescribeProof.MemberStacks.goodFor (DescribeProof.MemberStacks.linked_keeps
    inputs.accepts inputs.formed inputs.texts inputs.once) reach (.refl _) none_
  have straight : st.reach.redirect = [] := by
    have plain := (good.stands st mem).straight
    unfold Strand.reach
    split <;> exact plain
  have going : st.completed = false := by
    cases done : st.completed with
    | false => rfl
    | true =>
      have gone := (FrameReach.struct_reaches reach).done st mem done
      simp [FrameReach.owned, FrameReach.keys, frames] at gone
  have look : (ms n).strand? st.id = some st := by
    rw [StepWalk.found_id found]
    exact found
  refine ⟨straight, fun x => (inputs.alignedAt run (Nat.le_refl n)).homeLive reach x st f callers
    look going frames, ?_⟩
  obtain ⟨_, _, _, _, _, row⟩ := preparation_row (act := f.act) prepares
  refine values_of_run (seen := []) (acc := []) (k := fun refs =>
    .finish (.goto { f.point with caller := some (.launch none refs f.point.inside) })) straight rfl
    fun why stuck => owned (ms n) id why reach none_ ?_
  have ran : execRow st.reach (Code.rowAt b f.point f.act) (ms n).store [] = .stuck why := by
    change execRow st.reach (b.code.rowAt f.point f.act) (ms n).store [] = _
    rw [row]
    exact stuck
  rw [stepStrand_row live found going room pending mode]
  unfold rowStep
  rw [show ({ st with steps := st.steps + 1 } : Strand SourcePt).reach = st.reach from rfl]
  simp only [frames, ran]

#print axioms orderedValues

/-- The step of a preparation saves every name with the value it read, and steps
of other sources until turn `j` leave the strand there. So the launch at `j` has
the evidence `Copies.installOrdered` asks for, whatever ran in between. -/
theorem SavedReads.preparation {b : Started SiteCode} {env : Env}
    {ms : Nat → Machine SourcePt} {n j : Nat} {id : StrandId} {parent : Strand SourcePt} {f : Frame SourcePt}
    {names : List String} {value : String → Held}
    (frame : RunningFrame b env (ms n) id parent f)
    (prepares : b.code.preparationNames f.point = some names)
    (reads : SavedReads parent.reach (ms n).store (homeIn f.point.inside f.act) names value)
    (straight : parent.reach.redirect = [])
    (step : stepBy b env (ms n) id = some (ms (n + 1))) (later : n < j)
    (others : ∀ l, n < l → l < j → ∃ src, src ≠ .strand id ∧ stepAt b env (ms l) src = some (ms (l + 1))) :
    ∃ st g, (ms j).strand? id = some st ∧ st.pending = [] ∧ st.mode = .run ∧ g.act = f.act ∧
      st.frames = g :: parent.frames.tail ∧
      g.point = { f.point with
        caller := some (.launch none (names.map fun x => (x, value x)) f.point.inside) } ∧
      Preparation b env ms j st g := by
  obtain ⟨reach, live, found, pending, mode, callers, frames⟩ := frame
  obtain ⟨_, _, _, _, _, row⟩ := preparation_row (act := f.act) prepares
  let next : List (String × Held) → SourcePt := fun refs =>
    { f.point with caller := some (.launch none refs f.point.inside) }
  have ran := reads.run next [] []
  simp only [List.nil_append] at ran
  let g : Frame SourcePt := { f with point := next (names.map fun x => (x, value x)) }
  let st : Strand SourcePt := { parent with steps := parent.steps + 1, frames := g :: callers }
  have named : parent.id = id := ExitOthers.strand_id found
  subst named
  have after : (ms (n + 1)).strand? parent.id = some st := by
    obtain ⟨m', e, taken, made⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨_, ⟨x, there, active⟩, room⟩ := stepStrand_next_shape taken
    obtain rfl := Option.some.inj (found.symm.trans there)
    have result : execRow parent.reach (Code.rowAt b f.point f.act) (ms n).store [] =
        .ok (ms n).store (names.map fun x =>
          RowEvent.access (holderRead parent.reach (homeIn f.point.inside f.act) x) none)
          (.goto g.point) := by
      change execRow parent.reach (b.code.rowAt f.point f.act) (ms n).store [] = _
      rw [row]
      exact ran
    rw [stepStrand_row live found active room pending mode] at taken
    unfold rowStep at taken
    rw [show ({ parent with steps := parent.steps + 1 } : Strand SourcePt).reach = parent.reach from rfl] at taken
    simp only [frames, result, applyControl] at taken
    injection taken with eq _
    rw [made, ← eq]
    rw [ExitOthers.commit_strand?]
    refine FrameStep.strand?_setStrand_self _ (y := parent) rfl ?_
    change ((ms n).afterRow parent.id (ms n).store _).strand? parent.id = some parent
    unfold Machine.strand?
    rw [Machine.afterRow_strands]
    exact found
  have kept : ∀ d, n + 1 + d ≤ j → (ms (n + 1 + d)).strand? parent.id = some st ∧
      Reaches b env (Machine.start b) (ms (n + 1 + d)) := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨after, reach.tail (s := .strand parent.id) step⟩
    | succ d ih =>
      intro le
      obtain ⟨there, reached⟩ := ih (by omega)
      obtain ⟨src, ne, taken⟩ := others (n + 1 + d) (by omega) (by omega)
      exact ⟨CallProof.other_step reached taken there mode ne, reached.tail taken⟩
  have stays : ∀ l, n < l → l ≤ j → (ms l).strand? parent.id = some st := by
    intro l above le
    have := (kept (l - (n + 1)) (by omega)).1
    rwa [show n + 1 + (l - (n + 1)) = l by omega] at this
  refine ⟨st, g, stays j later (Nat.le_refl j), pending, mode, rfl, ?_, rfl, ?_⟩
  · rw [frames]
    rfl
  · intro x v mem
    refine ⟨n, .binding (homeIn f.point.inside f.act x) x, parent, f, callers, homeIn f.point.inside f.act, names,
      [], _, next, later, found, step, fun l above below => stays l above (Nat.le_of_lt below), frames, ?_, ran,
      fun refs => ⟨none, f.point.inside, rfl⟩, ?_, mem⟩
    · change RowPrefix parent.reach (b.code.rowAt f.point f.act) (ms n).store _ (ms n).store []
      rw [row]
      exact .entry
    · unfold Strand.reached
      rw [straight]
      rfl

#print axioms SavedReads.preparation

/-- The evidence a preparation of an ordered prefix runs on, from the prefix
alone. -/
theorem SavedReads.ofPrefix {b : Started SiteCode} {env : Env} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs b ty) (owned : OwnershipStopsIn b env NoneTaken)
    {ms : Nat → Machine SourcePt} {n : Nat} {id : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo b env ms n) (frame : OrderedFrame b env (ms n) id st f)
    (room : (ms n).exhausted env = false) {names : List String}
    (prepares : b.code.preparationNames f.point = some names) :
    ∃ value, SavedReads st.reach (ms n).store (homeIn f.point.inside f.act) names value := by
  obtain ⟨straight, live, bound⟩ := orderedValues inputs owned run frame room prepares
  refine ⟨fun x =>
    ((ms n).store.root? (.binding (homeIn f.point.inside f.act x) x)).getD (.ref (Place.binding f.act x)),
    .ofBindings straight (fun x _ => live x) fun x mem => ?_⟩
  obtain ⟨v, got⟩ := bound x mem
  simp [got]

/-- From an ordered prefix that takes the preparation's step at turn `n`, with
steps of other sources alone after it, to the launch at turn `j`: the starter
still stands there with every name saved, and each saved value has the read that
gave it. -/
theorem Preparation.ofPrefix {b : Started SiteCode} {env : Env} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs b ty) (owned : OwnershipStopsIn b env NoneTaken)
    {ms : Nat → Machine SourcePt} {n j : Nat} {id : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo b env ms n) (frame : OrderedFrame b env (ms n) id st f) {names : List String}
    (prepares : b.code.preparationNames f.point = some names)
    (step : stepBy b env (ms n) id = some (ms (n + 1))) (later : n < j)
    (others : ∀ l, n < l → l < j → ∃ src, src ≠ .strand id ∧ stepAt b env (ms l) src = some (ms (l + 1))) :
    ∃ after g, (ms j).strand? id = some after ∧ after.frames = g :: st.frames.tail ∧ g.act = f.act ∧
      (∃ value : String → Held, g.point = { f.point with
        caller := some (.launch none (names.map fun x => (x, value x)) f.point.inside) }) ∧
      Preparation b env ms j after g := by
  obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit step
  have room := (stepStrand_next_shape taken).2.2
  obtain ⟨straight, _⟩ := orderedValues inputs owned run frame room prepares
  obtain ⟨value, reads⟩ := SavedReads.ofPrefix inputs owned run frame room prepares
  obtain ⟨after, g, there, _, _, act_, frames, saved, prep⟩ :=
    reads.preparation frame.1 prepares straight step later others
  exact ⟨after, g, there, frames, act_, ⟨value, saved⟩, prep⟩

#print axioms SavedReads.ofPrefix
#print axioms Preparation.ofPrefix

section Kinds

variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
  {fs : List (Frame SourcePt)} {val : Valuation} {entry : Store} {act : ActId} {before : Nat → Option Store}
  {a : AState Ty} {node : Node Ty}

/-- Where a node does nothing but prepare references, each value its row reads is
one. The attempts say so of the value found, so the names must have values. -/
theorem references_of_attempts (straight : r.redirect = [])
    (alone : ∀ e ∈ node.evs, e.preparedName.isSome = true)
    {k : List (String × Held) → Row SourcePt} {names : List String} {seen : List (String × Held)}
    {acc : List RowEvent} (live : ∀ x ∈ names, home x ∈ s.acts)
    (bound : ∀ x ∈ names, ∃ v, s.root? (.binding (home x) x) = some v)
    (attempts : (readRefs home names seen k).attemptsAll r
      (attemptRealizes c prog nodeOf r fs val entry act before a node) s acc = true) :
    ∀ x ∈ names, ∀ v, s.root? (.binding (home x) x) = some v → v.targets.isSome = true := by
  induction names generalizing seen acc with
  | nil => exact fun x mem => nomatch mem
  | cons n names ih =>
    obtain ⟨v, got⟩ := bound n List.mem_cons_self
    have lookup : s.get? ((Place.binding (home n) n).redirectBy r.redirect) = some v := by
      rw [straight]
      exact got
    have allowed : ({ kind := .read, place := (Place.binding (home n) n).redirectBy r.redirect } : Access).defined
        s r.holding = true := by
      have there : s.placeExists ((Place.binding (home n) n).redirectBy r.redirect) = true := by
        rw [straight]
        change s.placeExists (Place.binding (home n) n) = true
        simp [Store.placeExists, Store.rootExists, Place.binding, live n List.mem_cons_self]
      have admits : ({ kind := .read, place := (Place.binding (home n) n).redirectBy r.redirect } : Access).admitted
          r.holding = true := by
        rw [straight]
        rfl
      rw [Access.defined, there, Store.holds, lookup, admits]
      simp
    rw [readRefs, Row.attemptsAll] at attempts
    obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp attempts
    simp only [allowed, lookup] at later
    have kind : v.targets.isSome = true := by
      unfold attemptRealizes at here
      simp only [Row.attempt, Bool.and_eq_true] at here
      obtain ⟨sa, index, fits⟩ := any_witness here.2
      simp only [Bool.and_eq_true] at fits
      have held := fits.1.1.2
      obtain ⟨pre, e, post, left, right, split, inside, _⟩ :=
        nodeAccesses_at (keyWidths val) c node.evs 0 a _ _ index
      obtain ⟨x, rfl⟩ := Ev.prepareRef_of_name (alone e (by rw [split]; simp))
      have listed : sa ∈ left ++ sa :: right := by simp
      rw [← inside] at listed
      have same : sa = ⟨.read, [bindingLoc x], false, none, some (.preparation x)⟩ := List.mem_singleton.mp listed
      subst same
      simp only [accessHeld, Option.all_some, Bool.and_eq_true, beq_iff_eq] at held
      obtain ⟨⟨_, place⟩, shape⟩ := held
      rw [straight] at place
      have root : Root.binding (home n) n = .binding act x := congrArg Place.root place
      rw [← root, got] at shape
      cases v with
      | owned _ => exact Bool.noConfusion (show false = true from shape)
      | ref _ _ => rfl
      | range _ _ _ => rfl
    intro x mem w found
    rcases List.mem_cons.mp mem with eq | rest
    · subst eq
      obtain rfl := Option.some.inj (got.symm.trans found)
      exact kind
    · exact ih (fun y hy => live y (List.mem_cons_of_mem _ hy)) (fun y hy => bound y (List.mem_cons_of_mem _ hy))
        later x rest w found

/-- The evidence a preparation needs, at any such frame whose node prepares
references: the values are the ones the machine holds, so the row runs to its end
and saves the whole list (`SavedReads.run`, `PreparedReads.saved`). -/
theorem PreparedReads.ofPrefix {R : Realized (Started SiteCode) SourcePt Ty} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs R.code ty) (owned : OwnershipStopsIn R.code R.env NoneTaken)
    (attempts : RowsAttemptTheirNode R)
    {ms : Nat → Machine SourcePt} {n : Nat} {id : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (run : RunTo R.code R.env ms n) (frame : OrderedFrame R.code R.env (ms n) id st f)
    (room : (ms n).exhausted R.env = false) {names : List String}
    (prepares : R.code.code.preparationNames f.point = some names)
    {fn j : Nat} (point : R.nodeOf f.point = some (fn, j))
    (found : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node))
    (alone : ∀ e ∈ node.evs, e.preparedName.isSome = true) :
    ∃ value, PreparedReads st.reach (ms n).store (homeIn f.point.inside f.act) names value := by
  obtain ⟨straight, live, bound⟩ := orderedValues inputs owned run frame room prepares
  obtain ⟨value, reads⟩ := SavedReads.ofPrefix inputs owned run frame room prepares
  obtain ⟨_, _, _, _, _, row⟩ := preparation_row (act := f.act) prepares
  have tried := (attempts (ms n) id st f fn j c a node frame point found).1
  change (R.code.code.rowAt f.point f.act).attemptsAll _ _ _ _ = true at tried
  rw [row] at tried
  have kinds := references_of_attempts straight alone (fun x _ => live x) bound tried
  refine ⟨value, reads, fun x mem => kinds x mem _ ?_⟩
  have got := reads.lookup x mem
  rw [holderRead, straight] at got
  exact got

end Kinds

#print axioms references_of_attempts
#print axioms PreparedReads.ofPrefix

end Kernel.MemberEntry
