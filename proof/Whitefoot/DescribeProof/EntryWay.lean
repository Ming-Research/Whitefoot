module

public import Whitefoot.DescribeProof.AlikeContents
public import Whitefoot.DescribeProof.ConstantsPlaced
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.StateProof.Entry
public import Whitefoot.StateProof.Measures

/-!
# The way from a function's entry to its first point (part L8, #1992)

An activation's first arrival stands at the first point of its function, and
the code comes there from the function's entry past the invariant statements
before that point (`buildFn`). Of those transfers only the last has acts, which
give the constants the body names their roots (`bodyConstants`) and change
nothing of the arrival. So the way has one arrival, the machine's own
(`entry_way`).

- `entry_state`, `invariant_state`: each state on that way has the roots, the
  names and the known references of the entry's (`QuietWF`), and the state at the
  first point besides them the constants' roots (`ConstantsPlaced.EntryLike`).
- `entry_follows`: each root there is at its version at entry, so the versions
  of the referents are what the store holds: the snapshot a formal's
  agreement compares is the entry store, and that is the store here.
- `valid_newest`: a machine's reading agrees with the machine itself.
- `slots_new`: the first row of a statement takes no hidden slot but the
  result of an earlier row, which an activation that ran no row has none of.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof

open Others OtherSteps StateProof StateProof.Extend FormsProof
open _root_.Kernel.DescribeProof.Formed

theorem held_same : ∀ x : Option Held, sameHeld x x = true
  | none => rfl
  | some h => held_same_refl h

/-! ## The states before a function's first point -/

section States

variable {σ : StateSetting}

theorem raw_entry_state (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    QuietWF (entryRoots σ sig) (stateAtEntry σ sig) := by
  have w : WF (entryRoots σ sig) := wellFormed_iff.1 (entryRoots_wellFormed laws formed)
  have values := valuesFor_inv laws w (entryNames σ sig) (entryRoots σ sig).rootVer (some (entryUses σ sig))
  rw [stateAtEntry_eq]
  generalize (entryRoots σ sig).valuesFor (entryNames σ sig) (entryRoots σ sig).rootVer (some (entryUses σ sig)) = r
    at values ⊢
  have one := factsWF_foldl (g := fun (st : State σ) ((s, i) : Stated × Nat) =>
      st.addMapped s!"entry requirement {i}" s r.2 .entry) values.wf sig.contract.requires.zipIdx
    fun s _ ws x _ => by
      obtain ⟨t, i⟩ := x
      exact addMapped_wf ws _ t r.2 .entry none (.inl rfl)
  have two := factsWF_foldl (g := fun (st : State σ) ((s, i) : Stated × Nat) =>
      st.addMapped s!"entry invariant {i}" s r.2 .entry) one.2 (entryInvariants σ sig).zipIdx
    fun s _ ws x _ => by
      obtain ⟨t, i⟩ := x
      exact addMapped_wf ws _ t r.2 .entry none (.inl rfl)
  exact ⟨(values.quiet.trans one.1.quiet).trans two.1.quiet, two.2⟩

theorem measures_state (laws : StateLaws σ) {base st : State σ} (h : QuietWF base st) :
    QuietWF base st.readMeasures :=
  have more := readMeasures_more laws h.2
  ⟨h.1.trans more.quiet, more.wf⟩

theorem entry_state (laws : StateLaws σ) {sig : EntrySig σ} (formed : sig.formed = true) :
    QuietWF (entryRoots σ sig) (stateAtEntry σ sig).readMeasures :=
  measures_state laws (raw_entry_state laws formed)

theorem invariant_state (laws : StateLaws σ) {derives : State σ → Obligation → Bool} {base st : State σ}
    (h : QuietWF base st) (inv : LocalInvariant) (site : String) :
    QuietWF base (st.localInvariant derives inv site).readMeasures := by
  refine measures_state laws ?_
  unfold State.localInvariant
  split
  · dsimp only
    have values := valuesFor_inv laws h.2 (Stated.rel inv.rel).names (fun _ => none)
      (some (Stated.rel inv.rel).readUses)
    generalize st.valuesFor (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses) = r
      at values ⊢
    obtain ⟨t, m⟩ := r
    dsimp only
    have mapped := addMapped_wf values.wf site (.rel inv.rel) m .invariant none (.inl rfl)
    exact ⟨(h.1.trans values.quiet).trans mapped.1.quiet, mapped.2⟩
  · exact h

/-! ## What such a state says of an arrival -/

theorem typedProblem_none {h : Option Held} {ty : Option σ.Ty} {m : String}
    (typed : ∀ x t, h = some x → ty = some t → typedHeld σ x t = true) : typedProblem σ h ty m = [] := by
  cases h with
  | none => rfl
  | some x =>
    cases ty with
    | none => rfl
    | some t =>
      show problemUnless (typedHeld σ x t) m = []
      rw [typed x t rfl rfl]
      rfl

theorem sameProblem_none {x y : Option Held} {m : String} (same : x = y) : problemUnless (sameHeld x y) m = [] := by
  rw [same, held_same]
  rfl

/-- A root that is no referent of a parameter has no problem where the state
covers the arrival. -/
theorem ordinary_follows {st : State σ} {a : ArrivalAt σ} {v : SValuation} {r ver : String} {p : Place}
    (place : a.place r = some p) (formal : st.formal? r = none)
    (agrees : RootAgreement st (evalAll σ v st) a.entry a.store r ver p) :
    rootProblems σ st a (evalAll σ v st) r ver = [] := by
  unfold RootAgreement at agrees
  rw [formal] at agrees
  obtain ⟨holds, typed, entry⟩ := agrees
  unfold rootProblems
  rw [place]
  show placedRootProblems σ st a (evalAll σ v st) r ver p = []
  unfold placedRootProblems
  rw [formal]
  show ordinaryRootProblems σ st a (evalAll σ v st) r ver p = []
  unfold ordinaryRootProblems
  rw [sameProblem_none holds, typedProblem_none typed]
  split
  · rename_i has
    obtain ⟨before, typed'⟩ := entry has
    rw [sameProblem_none before, typedProblem_none typed']
    rfl
  · rfl

/-- At a point before the body's first act each version is what the store
holds. -/
theorem entry_follows {sig : EntrySig σ} (formed : sig.formed = true) {st : State σ}
    (like : ConstantsPlaced.EntryLike (entryRoots σ sig) st) {a : ArrivalAt σ} {v : SValuation}
    (same : a.entry = a.store)
    (covers : CoversUnder σ st a v) : versionsFollow σ st v a = true := by
  rw [versionsFollow_eq]
  refine List.all_eq_true.2 fun x mem => ?_
  obtain ⟨r, ver⟩ := x
  obtain ⟨p, place, agrees⟩ := covers.2.2.2.1 (r, ver) mem
  rcases like.roots _ mem with own | ⟨c, root⟩
  rotate_left
  · have root : r = State.constRootName c := root
    subst root
    have formal := like.constant_own formed c
    unfold rootFollows
    dsimp only at place agrees ⊢
    rw [formal]
    dsimp only
    rw [ordinary_follows place formal agrees]
    rfl
  have version : ver = entryVerName r := (entryRoots_root_mem formed own).1
  subst version
  unfold rootFollows
  dsimp only at place agrees ⊢
  cases formal : st.formal? r with
  | none =>
    dsimp only
    rw [ordinary_follows place formal agrees]
    rfl
  | some d =>
    unfold RootAgreement at agrees
    rw [formal] at agrees
    dsimp only at agrees ⊢
    unfold formalAgreement at agrees
    dsimp only at agrees
    cases capture : contentIn (evalAll σ v st) d.capture with
    | none => simp [capture] at agrees
    | some h =>
      cases type : st.tyOf (entryVerName r) with
      | none => simp [capture, type] at agrees
      | some ty =>
        simp only [capture, type, Bool.and_eq_true, decide_eq_true_eq] at agrees
        have snapshot : contentValue (evalAll σ v st) (entryVerName r) = captureContents a.store h := by
          rw [← same]
          exact agrees.1.1.1.2
        dsimp only
        rw [snapshot]
        cases captureContents a.store h with
        | none => rfl
        | some w => exact AlikeProof.ownedAlike_refl w

theorem untouched_same (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Untouched σ st v a a :=
  ⟨List.all_eq_true.2 fun _ _ => held_same _, fun _ _ _ _ => rfl⟩

/-- A statement's first row takes no slot that an earlier row of it filled, but
the result of one before it. -/
theorem slots_new {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {c : SrcCode σ} {row : Row SourcePt}
    {pt : SourcePt} {act : ActId} {st : State σ} {v : SValuation} {a : ArrivalAt σ} (phase : pt.phase = 0)
    (empty : a.store.get? (Place.binding act (hiddenName "result" pt.pos)) = none) :
    slotsAgree σ st v a act (hiddenSlots prm sp source c row pt act) = true := by
  unfold slotsAgree hiddenSlots
  dsimp only
  rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine List.all_eq_true.2 fun x mem => ?_
    obtain ⟨slot, name, part⟩ := x
    have only : ∀ p : Place, (slot, name, part) ∈ (if p = Place.binding act (hiddenName "result" pt.pos) then
        [(hiddenName "result" pt.pos, s!"{pt.pos}.0 result", (none : Option (Nat × Nat)))] else []) →
        slot = hiddenName "result" pt.pos := by
      intro p h
      split at h
      · exact (Prod.mk.inj (List.mem_singleton.1 h)).1
      · cases h
    have is : slot = hiddenName "result" pt.pos := by
      split at mem
      · exact only _ mem
      · exact only _ mem
      · cases mem
    subst is
    dsimp only
    rw [empty]
  · rw [phase]
    rfl
  · split
    · split
      · simp [phase]
      · rfl
    · rfl

end States

/-! ## The way -/

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed}

/-- A machine's reading of an arrival agrees with the machine at every point. -/
theorem valid_newest (validity : ReadsTrace (R.setting src) (R.history src)) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (p : SPt) :
    R.ValidIn src f.readAct m.view [] p (R.reading src m prior s f) := by
  intro st _
  refine ⟨List.all_eq_true.2 fun r _ => ?_, List.all_eq_true.2 fun r _ => ?_, List.all_eq_true.2 fun r _ => ?_⟩
  · unfold Reader.reading arrivalRead placesAt
    dsimp only
    cases referentBinding r.1 with
    | some x => rfl
    | none => simp
  · show ((R.setting src).refValid (R.history src m.trace) (.binding f.readAct r.1) ==
      Kernel.refValid (m.trace.push ⟨[], .scopeEnd [], [], false⟩) (.binding f.readAct r.1)) = true
    rw [(validity m.trace _).1, beq_iff_eq, Bool.eq_iff_iff]
    constructor
    · intro now
      obtain ⟨i, ts, base, last⟩ := ConsumeKeeps.lastBind_of_valid now
      have silent : Unbinding (⟨[], .scopeEnd [], [], false⟩ : Event) := fun _ _ _ kind => by cases kind
      exact Creation.valid_push last now _ (last_unbinding silent) (spares_none rfl)
        (Creation.completes_none fun _ kind => by cases kind)
    · intro later
      have joined : m.trace ++ ([⟨[], .scopeEnd [], [], false⟩] : List Event).toArray =
          m.trace.push ⟨[], .scopeEnd [], [], false⟩ := by
        apply Array.ext'
        simp
      refine (valid_since [⟨[], .scopeEnd [], [], false⟩] m.trace (fun e he q ts b kind => ?_) ?_).1
      · rw [List.mem_singleton.1 he] at kind
        cases kind
      · rw [joined]
        exact later
  · rw [Bool.or_eq_true]
    refine .inr ?_
    rw [Option.all_eq_true]
    intro p _
    rw [Option.all_eq_true]
    intro h there
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have here : (R.reading src m prior s f).store.get? p = some h := there
      rw [here]
      exact held_same _
    · rw [Bool.or_eq_true]
      exact .inr (List.all_eq_true.2 fun q _ => held_same (m.store.get? q))

/-- The moment of an activation's first arrival is the machine it arrives in. -/
theorem moment_first {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (first : R.lastPoint src prior s f = none) : R.Moment src m prior s f m.view [] :=
  .inl ⟨fun _ _ sub _ own ready => arrived_before ex sub ready own first, rfl, rfl⟩

/-- The point of a function's entry. -/
def entryPt (g : SourceFn) : SPt := { fn := g.name, pos := [], tag := "entry" }

/-- Past the invariant statements a walk meets before the point `q`, with no
act before the last transfer's, the arrival stays the one at its start, and the
states stay like the first. `ends` says what the acts `last` of the last transfer
make of such a state. -/
theorem chain_way (laws : StateLaws (R.setting src)) (accepts : R.Accepts src) (reads : R.Reads src)
    {base : State (R.setting src)} {f : SourceFn} {inv : SPos → Option LocalInvariant} {b q : SPt}
    {stq : State (R.setting src)} (state : R.stateAt src q = some stq) {a : ArrivalAt (R.setting src)}
    {passes : SPt → ArrivalAt (R.setting src) → Prop} (passing : ∀ p, passes p a)
    {last : List (Act (R.setting src))} {Like : State (R.setting src) → Prop}
    (ends : ∀ st inputs, QuietWF base st → st.actsFormed last = true →
      Like (st.applyAll last) ∧ ∃ out, ActsTaken (R.setting src) st last a a inputs out)
    (measured : ∀ st, Like st → Like st.readMeasures) :
    ∀ (passed : List Passed) (start : SPt) (j : Nat) (pts : List (SPt × Into (R.setting src) SPt)),
      (∀ x ∈ (passChain f inv b "entry" (start, []) passed j pts).1, x ∈ (R.symbolic src).table) →
      SymCode.into (R.symbolic src) q = .step (passChain f inv b "entry" (start, []) passed j pts).2.1.1
        ((passChain f inv b "entry" (start, []) passed j pts).2.1.2 ++ last) →
      ∃ st, R.stateAt src start = some st ∧ ∀ inputs, QuietWF base st →
        Like stq ∧ ∃ to_, R.StepWay src passes start a inputs q a to_ := by
  have ordered := (acceptedCodeFormed R src accepts reads).1
  have stop : ∀ start, SymCode.into (R.symbolic src) q = .step start last →
      ∃ st, R.stateAt src start = some st ∧ ∀ inputs, QuietWF base st →
        Like stq ∧ ∃ to_, R.StepWay src passes start a inputs q a to_ := by
    intro start into
    have made := state_made ordered state
    rw [into] at made
    simp only [transfer, transferRule, Option.map_eq_some_iff] at made
    obtain ⟨_, ⟨st, there, rfl⟩, eq⟩ := made
    have formed : st.actsFormed last = true := by
      obtain ⟨_, _, here⟩ := formed_into (acceptedCodeFormed R src accepts reads) state
      rw [into] at here
      change ((R.stateAt src start).map (·.actsFormed last)).getD true = true at here
      have there : R.stateAt src start = some st := there
      rw [there] at here
      exact here
    refine ⟨st, there, fun inputs like => ?_⟩
    obtain ⟨more, out, taken⟩ := ends st inputs like formed
    exact ⟨eq ▸ measured _ more, out, .last _ _ _ _ _ _
      (.step start q last st a a inputs out into there taken) (passing q)⟩
  intro passed
  induction passed with
  | nil =>
    intro start j pts _ into
    exact stop start (by simpa only [passChain, List.nil_append] using into)
  | cons p rest ih =>
    intro start j pts listed into
    cases p with
    | header q' => exact stop start (by simpa only [passChain, List.nil_append] using into)
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv b "entry" (start, ([] : List (Act (R.setting src))))
            (.invariant ipos :: rest) j pts = passChain f inv b "entry" (start, []) rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step] at listed into
        exact ih start (j + 1) pts listed into
      | some i =>
        obtain ⟨v, tagged, step⟩ : ∃ v : SPt, v.tag ≠ "" ∧
            passChain f inv b "entry" (start, ([] : List (Act (R.setting src)))) (.invariant ipos :: rest) j pts =
              passChain f inv b "entry" (v, []) rest (j + 1)
                (pts ++ [(v, .invariant start [] i s!"invariant {ipos}")]) := by
          refine ⟨{ b with tag := s!"entry invariant {j}" }, fun e => ?_, ?_⟩
          · have one := tagClass_entryInvariant j
            rw [show s!"entry invariant {j}" = "" from e, tagClass_empty] at one
            cases one
          · rw [passChain]
            simp only [found]
            rfl
        rw [step] at listed into
        obtain ⟨sv, atv, more⟩ := ih v (j + 1) _ listed into
        obtain ⟨new, list, _⟩ := passChain_facts f inv b "entry" rest (v, []) (j + 1)
          (pts ++ [(v, .invariant start [] i s!"invariant {ipos}")])
        have here : SymCode.into (R.symbolic src) v = .invariant start [] i s!"invariant {ipos}" :=
          into_entry (table_nodup R src reads) (listed _ (by rw [list]; simp))
        have made := state_made ordered atv
        rw [here] at made
        simp only [transfer, transferRule, Option.map_eq_some_iff] at made
        obtain ⟨_, ⟨st, there, rfl⟩, eq⟩ := made
        refine ⟨st, there, fun inputs like => ?_⟩
        obtain ⟨like, to_, way⟩ := more (FromInput (st.applyAll []) a inputs)
          (eq ▸ invariant_state laws like i s!"invariant {ipos}")
        exact ⟨like, to_, .more start v q a a a inputs _ to_
          (.invariant v start [] i s!"invariant {ipos}" st a a inputs inputs here there (.nil _ _ _)) (passing v)
          tagged way⟩

/-- What the code has at a function's entry. -/
theorem entry_into (reads : R.Reads src) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig) :
    SymCode.into (R.symbolic src) (entryPt g) = .entry sig := by
  obtain ⟨settled, sig', entry', table, _⟩ := part_built R src reads g hg
  rw [entry] at entry'
  cases entry'
  refine into_entry (table_nodup R src reads) ?_
  rw [symbolic_table]
  refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
  rw [table, buildFn_table _ _ _ g settled entry]
  simp [entryPt]

/-- The way from a function's entry to its first point, for an activation that
arrives there first: the arrival is the machine's throughout, so it settles
into itself, the versions follow the store, and no hidden slot is filled. -/
theorem entry_way (laws : StateLaws (R.setting src)) (validity : ReadsTrace (R.setting src) (R.history src))
    (accepts : R.Accepts src) (reads : R.Reads src) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig) (formed : sig.formed = true)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (first : R.lastPoint src prior s f = none) (point : f.point = entryOf g)
    (same : (R.reading src m prior s f).entry = m.store)
    (empty : m.store.get? (Place.binding f.readAct (hiddenName "result" f.point.pos)) = none) :
    ∃ last to_, (∃ t ends, R.Moment src m prior s f t ends ∧
        R.StepWay src (R.ValidIn src f.readAct t ends) (entryPt g) (R.reading src m prior s f) (fun _ => True)
          (SPt.of f.point) last to_) ∧
      Settles (R.symbolic src) (R.derives src) (SPt.of f.point) to_ last (R.reading src m prior s f) ∧
      VersionsFollowStore (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) to_ ∧
      R.SlotsHold src f (R.reading src m prior s f) to_ := by
  obtain ⟨settled, sig', entry', table, _⟩ := part_built R src reads g hg
  rw [entry] at entry'
  cases entry'
  have listed : ∀ x ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) g settled).table,
      x ∈ (R.symbolic src).table := fun x hx => by
    rw [symbolic_table]
    exact List.mem_flatMap.2 ⟨g, hg, table ▸ hx⟩
  rw [buildFn_table _ _ _ g settled entry] at listed
  obtain ⟨stq, state⟩ := entered_stated R src accepts (m := entryOf g) (.inl (List.mem_map.2 ⟨g, hg, rfl⟩))
  have state : R.stateAt src (SPt.of (entryOf g)) = some stq := state
  have last : SymCode.into (R.symbolic src) (SPt.of (entryOf g)) = _ :=
    into_entry (table_nodup R src reads) (listed (_, _) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))))))
  have reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m :=
    ClauseReads.reaches_of_mem ex List.mem_cons_self
  obtain ⟨st, there, way⟩ := chain_way (base := entryRoots (R.setting src) sig) (f := g)
    (inv := (R.stateParams src).localInvariant g) (b := entryPt g) laws accepts reads state
    (a := R.reading src m prior s f) (passes := R.ValidIn src f.readAct m.view [])
    (valid_newest validity m prior s f) (last := bodyConstants (R.setting src) (R.params src) (R.source src) g)
    (Like := ConstantsPlaced.EntryLike (entryRoots (R.setting src) sig))
    (fun st inputs like formed' => ConstantsPlaced.constants_taken laws formed (fun c => FormsProof.reading_constant c)
      (fun k ty folded known => by
        obtain ⟨-, w, bound, typed, int⟩ := reads.constants k ty folded known
        exact ⟨w, StateProof.typedHeld_of_typed laws typed, int, ClauseReads.constants_stand reach bound⟩)
      (fun x => "body constant " ++ x) (usedConstantNames (R.setting src) (R.params src) (R.source src) g) st inputs
      (ConstantsPlaced.entryLike_quiet formed like) formed')
    (fun _ like => ConstantsPlaced.entryLike_measures laws like) (entryWith g).2 (entryPt g) 0 [] (fun x hx => listed x
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_of_mem _ hx))))))) last
  have made := state_made (acceptedCodeFormed R src accepts reads).1 there
  rw [entry_into reads hg entry] at made
  simp only [transfer, transferRule, Option.map_some, Option.some.injEq] at made
  obtain ⟨like, to_, way⟩ := way (fun _ => True) (made ▸ entry_state laws formed)
  rw [← point] at way state
  refine ⟨R.reading src m prior s f, to_, ⟨m.view, [], moment_first ex first, way⟩,
    ⟨rfl, rfl, fun st _ v _ _ => untouched_same st v _⟩, fun st at_ v _ covers => ?_, fun st _ v _ _ => ?_⟩
  · have at_ : R.stateAt src (SPt.of f.point) = some st := at_
    rw [state] at at_
    cases at_
    exact entry_follows formed like same covers
  · exact slots_new (by rw [point]; exact entry_phase g) empty

end DescribeProof

end Kernel
