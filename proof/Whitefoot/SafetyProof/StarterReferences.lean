module

public import Whitefoot.OwnProofs.Resolution
public import Whitefoot.OwnProofs.StateHeld
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.SafetyProof.BindingRecords
public import Whitefoot.SafetyProof.LaunchTurn
public import Whitefoot.SafetyProof.StarterLanded

/-! # The references a first launch saves

Of a launch with none before it, chapter 7's results at the machine that
launches (`LandsAt`) say what each saved reference still selects there. They
also say that no machine stepped from before stood at a launch. So the step
that saved the references is the last one before the launch: a launch that
waits while another strand steps is outside these results. -/

@[expose] public section

namespace Kernel.MemberEntry
open CallProof ExitHistory
open ReadyArrivalsProof (running_of_stepAt)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {es : Entries} {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}

/-- The starter does not stand at its launch at any earlier machine. -/
theorem neverBefore (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms p)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) {l : Nat} (lt : l < j) :
    (ms l).strand? st.id ≠ some st := by
  intro look
  have le := Nat.le_of_lt L.begins.lt
  obtain ⟨_, step⟩ := run.2 l (Nat.lt_trans lt L.begins.lt)
  obtain ⟨s, here, _, _, finish⟩ := sourceLaunchRow L
  have row : (Code.rowAt (R.started src start received) g.point g.act : Row SourcePt) = .finish (.overlap es cs q) := by
    show (R.started src start received).code.rowAt g.point g.act = _
    simp only [SiteCode.rowAt, here]
    exact finish
  obtain ⟨_, _, _, ready⟩ := L.running
  exact landed.launchFree (ms l) (steppedBefore (run.before le) lt) st.id st g (ms l).store [] es cs q
    ⟨run.started (Nat.le_trans (Nat.le_of_lt lt) le), running_of_stepAt step, look, ready.empty, ready.mode, _,
      ready.frames⟩ (by rw [row]; rfl)

/-- A saved reference was read in the starter's own activation, by the step
that led to the launch. That step left the reference's record as it was. -/
theorem savedAt (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms p) (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) {x : String} {v : Held} {n : Nat}
    {r : Root} (read : ReadAt (R.started src start received) env ms j st g x v n r) {ts : List Place}
    (targets : v.targets = some ts) :
    n + 1 = j ∧ r = .binding g.act x ∧ ∃ i, lastBind (ms n).trace (.binding g.act x) = some (i, ts, v.support) ∧
      lastBind (ms j).trace (.binding g.act x) = some (i, ts, v.support) := by
  have value := read.lookup.1
  obtain ⟨parent, frame, fs, home, _, _, _, _, lt, look, _, stay, frames, homes, _, _, _, whole, mem⟩ := read
  have here := run.before (Nat.le_of_lt L.begins.lt)
  have last : n + 1 = j := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with more | eq
    · exact (neverBefore landed run L more (stay _ (Nat.lt_succ_self n) more)).elim
    · exact eq
  have need : g.point.refs ≠ [] := by
    intro eq
    rw [eq] at mem
    cases mem
  obtain ⟨⟨n', lt'⟩, parent', frame', fs', events, look', frames', idle, mode, step, stay', own, ran, reads⟩ :=
    SavedTurn.savedRow inputs run L need
  dsimp only at look' step stay' ran
  have last' : n' + 1 = j := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt') with more | eq
    · exact (neverBefore landed run L more (stay' _ (Nat.lt_succ_self n') more)).elim
    · exact eq
  obtain rfl : n' = n := Nat.succ.inj (last'.trans last.symm)
  obtain rfl := Option.some.inj (look'.symm.trans look)
  obtain ⟨rfl, rfl⟩ := List.cons.inj (frames'.symm.trans frames)
  have past := landed.before (steppedBefore here lt)
  have reach := past.source
  have among : parent' ∈ (ms n').strands := List.mem_of_find?_eq_some look
  have top : frame' ∈ parent'.frames := by rw [frames]; exact List.mem_cons_self
  have running : (w.realized src env start received).run.Running (ms n') st.id parent' frame' :=
    Realized.run_running.mpr ⟨past.reaches, running_of_stepAt (src := .strand st.id) step, look, idle, mode, fs', frames⟩
  have inside : frame'.point.inside = none := by
    have point := barePoints (c := R.started src start received) (sourceJudged past.accepts) past.contexts.sites
      (sitesFollow_of_formed past.contexts.sites) past.rows.texts past.rows.once past.reaches past.launchFree
      parent' among frame' top
    rcases point with plain | ⟨_, _, launched, _⟩
    · simp only [SourcePt.inside, plain]
    · simp only [SourcePt.inside, launched]
  have root : r = .binding g.act x := by
    have straight : parent'.reach.redirect = [] :=
      Hold.reach_redirect_nil _ ((reached_inv1 reach.1 reach.2.2.1).1.2.2 parent' among).redirect
    have same : parent'.reached (Place.binding (home x) x) = Place.binding (home x) x := by
      unfold Strand.reached
      rw [straight]
      rfl
    have eq := congrArg Place.root (same.symm.trans whole)
    rw [homes, inside] at eq
    exact eq.symm
  subst root
  obtain ⟨i, _, before, _⟩ := recordedAt reach (.binding g.act x) v ts value targets
  refine ⟨last, rfl, i, before, ?_⟩
  have after := FrameSteps.control_after reach running (u := (ms n').store) (es := events) (ctl := .goto g.point) ran step
    (reach.2.2.1.allocated among top) x
  have quiet : FrameSteps.Silent (ms n').trace ((ms n').afterRow st.id (ms n').store events).trace := by
    rw [RowKept.trace_after _ (recording reach)]
    refine FrameSteps.silent_append fun kind mem r ts b eq => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    obtain ⟨a, v, rfl⟩ := reads e he
    cases eq
  rw [own] at after
  rw [← last, after, quiet _]
  exact before

/-- At the launch, a saved reference that is valid there is still held by its
variable, with the places and the keys it was read with. -/
theorem savedHeld (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms p) (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) {x : String} {v : Held} {n : Nat}
    {r : Root} (read : ReadAt (R.started src start received) env ms j st g x v n r) {ts : List Place}
    (targets : v.targets = some ts) (valid : ValidAt w src g.point x) :
    ∃ fn i b input h held, w.nodeOf g.point = some (fn, i) ∧ (R.bodies src)[fn]? = some b ∧
      (w.realized src env start received).run.stateAt fn i = some input ∧ h ∈ input.holders ∧ h.name = x ∧
      h.invalid = none ∧ (ms j).store.root? (.binding g.act x) = some held ∧ held.targets = some ts ∧
      held.support = v.support ∧ refValid (ms j).trace (.binding g.act x) = true := by
  obtain ⟨_, _, i₀, _, record⟩ := savedAt landed run inputs L read targets
  obtain ⟨_, _, _, ready⟩ := L.running
  obtain ⟨fn, i, cx, input, node, h, point, found, find, ok⟩ := valid
  obtain ⟨b, body, ins, _, _⟩ := nodeAt?_some found
  have state : (w.realized src env start received).run.stateAt fn i = some input := Realized.stateAt_of body ins
  have name : h.name = x := by simpa using List.find?_some find
  have holder := List.mem_of_find?_eq_some find
  have agree := (landed.run.agree).2 (running_of_stepAt (run.2 j L.begins.lt).choose_spec) st.id st ready.lookup
  rw [ready.frames] at agree
  obtain ⟨⟨fn', i', b', a, point', body', state', holds⟩, _⟩ := agree
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((show w.nodeOf g.point = some (fn', i') from point').symm.trans point))
  obtain rfl := Option.some.inj (state'.symm.trans state)
  obtain ⟨held, ts', get, kept, _, _, current, _⟩ := holder_of_frameAgrees holds holder ok
  rw [name] at get current
  obtain ⟨i₁, _, record', _⟩ := recordedAt landed.landed.arrived _ held ts' get kept
  have same := Option.some.inj (record'.symm.trans record)
  obtain rfl : ts' = ts := congrArg (·.2.1) same
  have support : held.support = v.support := congrArg (·.2.2) same
  exact ⟨_, _, b, _, h, held, point, body, state, holder, name, ok, get, kept, support, current⟩

/-- The binding a saved reference was read at exists at the launch, and it is
selected there by the record the read found. -/
theorem selectedOfLanded (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms p) (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) {x : String} {v : Held} {n : Nat}
    {r : Root} (read : ReadAt (R.started src start received) env ms j st g x v n r) {ts : List Place}
    (targets : v.targets = some ts) (valid : ValidAt w src g.point x) :
    ∃ i, (ms j).store.rootExists (.binding g.act x) = true ∧
      Selected (.binding g.act x) ts v.support i (ms j).trace ∧ ∀ n r,
        ReadAt (R.started src start received) env ms j st g x v n r →
          Copies (R.started src start received) env ms (.binding g.act x) x v ts i n n r := by
  obtain ⟨_, _, i, _, record⟩ := savedAt landed run inputs L read targets
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, current⟩ := savedHeld landed run inputs L read targets valid
  obtain ⟨_, _, _, ready⟩ := L.running
  refine ⟨i, ?_, ⟨record, current⟩, fun n r read => ?_⟩
  · have live := landed.landed.arrived.2.2.1.frameLive (f := g) ready.lookup (by rw [ready.frames]; exact List.mem_cons_self)
    exact List.contains_iff_mem.mpr live
  · obtain ⟨_, rfl, i', before, record'⟩ := savedAt landed run inputs L read targets
    have same := Option.some.inj (record'.symm.trans record)
    obtain rfl : i' = i := congrArg Prod.fst same
    exact .original before

/-- The starter holds the object of each state a saved reference uses. -/
theorem heldOfLanded (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms p) (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k) {x : String} {v : Held} {n : Nat}
    {r : Root} (read : ReadAt (R.started src start received) env ms j st g x v n r) {ts : List Place}
    (targets : v.targets = some ts) (valid : ValidAt w src g.point x) {o : ObjId}
    (uses : ExitFacts.UsesState ts v.support o) : o ∈ st.reach.holding := by
  obtain ⟨fn, i, b, input, h, held, point, body, state, holder, name, ok, get, kept, support, _⟩ :=
    savedHeld landed run inputs L read targets valid
  obtain ⟨_, _, _, ready⟩ := L.running
  have live := running_of_stepAt (run.2 j L.begins.lt).choose_spec
  have top : g ∈ st.frames := by rw [ready.frames]; exact List.mem_cons_self
  have origin := frameStateOrigins atomicStackHolds _ _ _ (w.realized src env start received).run (ms j) st.id st
    landed.landed.arrived live ready.lookup g top fn i b input point body state o
    ⟨h, holder, ok, held, ts, by rw [name]; exact get, kept, by rw [support]; exact uses⟩
  have mem : o ∈ st.holding := by
    rcases origin with ⟨_, _, own⟩ | records
    · exact own
    · exact StateHeld.named_held atomicStackHolds landed.landed.arrived live ready.lookup g top o (.inl records)
  have same : st.reach.holding = st.holding := by
    cases eq : st.holding with
    | nil => rw [eq] at mem; cases mem
    | cons a rest => simp [Strand.reach, eq]
  rw [same]
  exact mem

/-- The name of a valid reference of the source is none the machine makes. -/
theorem validPlain (landed : LandsAt w permits src env start received (ms j)) {pt : SourcePt} {x : String}
    (valid : ValidAt w src pt x) : machineName x = false := by
  obtain ⟨fn, i, cx, input, node, h, point, found, find, _⟩ := valid
  obtain ⟨b, body, ins, atNode, _⟩ := nodeAt?_some found
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := landed.landed.arrived.1
  have declared := FirstEvent.declared_at names typed body (List.getElem?_eq_some_iff.mp atNode).1 ins
  have name : h.name = x := by simpa using List.find?_some find
  have ref := declared h (List.mem_of_find?_eq_some find)
  rw [name] at ref
  unfold Body.isRef Body.decl? at ref
  have all := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp names b (List.mem_of_getElem? body))).2
  cases at_ : (b.params ++ b.locals).find? (·.1 == x) with
  | none => simp [at_] at ref
  | some d =>
    have same : d.1 = x := by simpa using List.find?_some at_
    have mem : x ∈ (b.params ++ b.locals).map (·.1) := List.mem_map.mpr ⟨d, List.mem_of_find?_eq_some at_, same⟩
    have no := List.all_eq_true.mp all x (List.mem_append_left _ (List.mem_append_left _ mem))
    simpa using no

/-- Of a launch with none before it, what the launch takes of its starter
holds: the premise asks for nothing that a correct program cannot give. The
rows' attempts, the values' keys and the evidence and handle types of the
earlier rows are chapter 7's, for the same machines. -/
theorem firstStarterFacts (landed : LandsAt w permits src env start received (ms j))
    (run : RunTo (R.started src start received) env ms p) (inputs : CalleeRows.Inputs (R.started src start received) ty)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (tables : SourceTyped w.types (R.code src) (R.cells src) (R.answers src) (R.bodies src) w.nodeOf
      (R.functions src) (R.layout src).site)
    (attempts : AttemptsMatch w src env start received)
    (keys : KeysFollowTheirNode (R.started src start received) env (R.cells src) (R.answers src) (R.bodies src)
      w.nodeOf w.types w.ownVal w.keyOrigins)
    (literals : literalsWithoutHandles (R.bodies src) = true)
    (past : CountSteps.EvidenceBefore (w.realized src env start received).run (ms j))
    (types : (w.realized src env start received).run.Before
      (w.realized src env start received).run.RowsKeepHandleTypesAt (ms j)) :
    StarterFacts w src start received env ms j st g := by
  obtain ⟨_, _, _, ready⟩ := L.running
  have live := running_of_stepAt (run.2 j L.begins.lt).choose_spec
  have here := run.before (Nat.le_of_lt L.begins.lt)
  have rows := rowsOfLanded landed here attempts keys st
  have prep := starterPreparation w inputs run L tables rows
  refine ⟨rows, fun x v ts mem valid targets => ?_, fun x v ts o mem valid targets uses => ?_,
    writableOfLanded landed attempts live ready.lookup, wordsOfLanded landed literals past types live ready.lookup⟩
  · obtain ⟨n, r, read⟩ := prep x v mem
    obtain ⟨i, exist, selected, copies⟩ := selectedOfLanded landed run inputs L read targets valid
    refine ⟨_, i, exist, selected, fun n r read => ?_⟩
    obtain ⟨last, _, i', before, atLaunch⟩ := savedAt landed run inputs L read targets
    obtain rfl : i' = i := congrArg Prod.fst (Option.some.inj (atLaunch.symm.trans selected.recorded))
    exact ⟨n, copies n r read, recordSource landed here (validPlain landed valid) targets n
      (Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq last))) before⟩
  · obtain ⟨n, r, read⟩ := prep x v mem
    exact heldOfLanded landed run inputs L read targets valid uses

#print axioms neverBefore
#print axioms savedAt
#print axioms selectedOfLanded
#print axioms heldOfLanded
#print axioms firstStarterFacts

end Kernel.MemberEntry
