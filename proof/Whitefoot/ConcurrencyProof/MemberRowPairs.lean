module

public import Whitefoot.ConcurrencyProof.MemberPlaces
public import Whitefoot.ConcurrencyProof.StrandOrder
public import Whitefoot.ConcurrencyProof.MemberRows

/-!
# Rows two sibling members run at one machine (#1958)

Two members of a taken site stand each before a row at one machine. The two
rows need have no trace in common: where both are host calls and the host's
termination comes after one of them, neither may follow the other. So the views
are compared without one.

`MemberPrefixesMatch` places each member beside its run alone from its launch.
The run alone takes the same row to the same control, and a row and its control
make the same accesses in both runs (`rowAccesses`), so the views under which
the member's obligations were proved cover the actual accesses (`rowCovered`).
Both covers are under the one choice of views the facts at the machine give, so
the site's permission separates the accesses (`rowsApart`).
-/

@[expose] public section


namespace Kernel
namespace MemberRowPairs

open ReplaySteps (rowMachine)

variable {P : Type} {m n u v : Machine P} {y : StrandId} {hs : List ObjId}
  {ws ws' : List Access}

/-! ## The accesses a part of a step makes -/

/-- The write of a control to a place. -/
def wr (p : Place) : Access := { kind := .write, place := p }

/-- From `m` to `n` the trace grows by events whose accesses are those of `ws`. -/
def Makes (m n : Machine P) (ws : List Access) : Prop :=
  m.record = true → n.record = true ∧ ∃ es : List Event, n.trace.toList = m.trace.toList ++ es ∧
    ∀ a, (∃ e ∈ es, e.kind = .access a) ↔ a ∈ ws

theorem Makes.none (r : n.record = m.record) (t : n.trace = m.trace) : Makes m n [] :=
  fun h => ⟨r.trans h, [], by rw [t, List.append_nil], fun a => by simp⟩

theorem Makes.trans (f : Makes m n ws) (g : Makes n u ws') : Makes m u (ws ++ ws') := by
  intro h
  obtain ⟨r, es, t, each⟩ := f h
  obtain ⟨r', es', t', each'⟩ := g r
  refine ⟨r', es ++ es', by rw [t', t, List.append_assoc], fun a => ?_⟩
  rw [List.mem_append, ← each, ← each']
  constructor
  · rintro ⟨e, he, kind⟩
    rcases List.mem_append.mp he with h | h
    · exact .inl ⟨e, h, kind⟩
    · exact .inr ⟨e, h, kind⟩
  · rintro (⟨e, h, kind⟩ | ⟨e, h, kind⟩)
    · exact ⟨e, List.mem_append_left _ h, kind⟩
    · exact ⟨e, List.mem_append_right _ h, kind⟩

theorem Makes.before (f : Makes n u ws) (r : n.record = m.record) (t : n.trace = m.trace) :
    Makes m u ws := by
  intro h
  obtain ⟨r', es, t', each⟩ := f (r.trans h)
  exact ⟨r', es, by rw [t', t], each⟩

theorem Makes.set (f : Makes m n ws) (st : Strand P) : Makes m (n.setStrand st) ws := f

theorem Makes.noteLaunch (f : Makes m n ws) (o : StrandId) (site : Nat) (pt : P) :
    Makes m (n.noteLaunch o site pt) ws := f

theorem Makes.count (f : Makes m n ws) (o : StrandId) (cn : Counts) : Makes m (n.setCounts o cn) ws := f

theorem Makes.drop (f : Makes m n ws) (act : ActId) : Makes m (n.dropActivation act) ws := f

theorem Makes.emit (m : Machine P) (y : StrandId) {ks : List EvKind}
    (each : ∀ a, EvKind.access a ∈ ks ↔ a ∈ ws) : Makes m (m.emit y ks) ws := by
  intro h
  refine ⟨(Machine.emit_record _ _ _).trans h, _, PlaceFrame.emit_trace m y ks h, fun a => ?_⟩
  rw [← each]
  constructor
  · rintro ⟨e, he, kind⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have kind : k = .access a := kind
    exact kind ▸ hk
  · intro hk
    exact ⟨_, List.mem_map.mpr ⟨_, hk, rfl⟩, rfl⟩

theorem silent {ks : List EvKind} (h : ∀ a, EvKind.access a ∉ ks) :
    ∀ a, EvKind.access a ∈ ks ↔ a ∈ ([] : List Access) :=
  fun a => ⟨fun x => (h a x).elim, fun x => by cases x⟩

theorem bindSilent (act : ActId) (args : List (String × Held)) :
    ∀ a, EvKind.access a ∉ bindEvents act args := by
  intro a h
  obtain ⟨⟨name, value⟩, _, eq⟩ := List.mem_filterMap.mp h
  cases t : value.targets <;> simp [t] at eq

theorem makesWrite {p : Place} {h : Held} (ok : lifecycleWrite m y hs p h = .ok n) :
    Makes m n [wr p] := by
  obtain ⟨_, store, _, rfl⟩ := MemberRowControl.writeParts ok
  refine Makes.before (Makes.emit _ y fun a => ?_) rfl rfl
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> simp [RowEvent.toEvKind, wr]

theorem makesPairs : ∀ (ps : List (Place × Held)) {m n : Machine P}, writePairs m y hs ps = .ok n →
    Makes m n (ps.map fun pr => wr pr.1)
  | [], m, n, ok => by
    simp only [writePairs, Except.ok.injEq] at ok
    subst ok
    exact .none rfl rfl
  | (p, h) :: rest, m, n, ok => by
    simp only [writePairs] at ok
    split at ok
    · rename_i w first
      exact (makesWrite first).trans (makesPairs rest ok)
    · cases ok

theorem makesStarts (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Makes m (startMembers m s o site cells r i entries).1 []
  | [], _, _ => .none rfl rfl
  | (entry, args) :: rest, m, i => by
    rw [startMembers_cons]
    refine Makes.trans (ws := []) (ws' := []) ?_ (makesStarts s o site cells r rest _ (i + 1))
    refine Makes.before (n := startBase m s o site cells r i entry args)
      (Makes.emit _ s (silent fun a h => ?_)) rfl rfl
    rcases List.mem_cons.mp h with h | h
    · cases h
    · exact bindSilent _ _ a h

theorem makesInOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Makes m (inOrderMembers m o site i entries).1 []
  | [], _, _ => .none rfl rfl
  | (entry, args) :: rest, m, i => by
    rw [inOrderMembers_cons]
    exact (makesInOrder o site rest (inOrderNext m o site i args) (i + 1)).before rfl rfl

/-- The writes of a member's control, from what the control, the frames, the
strand's reach, the origin's counts and the host's writes say. -/
def controlWrites (reached : Place → Place) (cn : Counts) (writesOf : Nat → List Held) (f : Frame P)
    (fs : List (Frame P)) : Control P → List Access
  | .ret results =>
    match fs with
    | [] => []
    | _ :: _ => (if !f.dests.isEmpty then (f.dests.map reached).zip (results.map Held.owned) else []).map
        fun pr => wr pr.1
  | .create kind _ _ dest _ => [wr ⟨kind.root (f.origin, cn.creations), []⟩, wr (reached dest)]
  | .share _ dest _ => [wr (reached dest)]
  | .host _ _ _ dest writes _ =>
    ((writes.map reached).zip (writesOf cn.hostCalls)).map (fun pr => wr pr.1) ++ [wr (reached dest)]
  | .input dest _ => [wr (reached dest)]
  | _ => []

variable {env : Env} {st t : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
  {accs : List Access} {eff out : List Effect}

theorem returnMakes {results : List Owned} (member : st.member = true) (named : st.id.isEmpty = false)
    (to : st.resultTo = none)
    (ok : applyControl env u st f fs (.ret results) accs eff = .next v out) :
    Makes u v (controlWrites st.reached (u.counts f.origin) (env.inputs.hostWrites f.origin) f fs
      (.ret results)) := by
  cases fs with
  | cons g gs =>
    simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    case h_2 => cases ok
    rename_i w pairs
    cases ok
    exact Makes.set (Makes.trans (ws := [])
      (Makes.drop (Makes.emit _ _ (silent (JoinWrites.endQuiet _ _))) _) (makesPairs _ pairs)) _
  | nil =>
    have joins : (st.member = true) = True := eq_true member
    simp only [applyControl, to, named, joins, Option.toList_none, List.isEmpty_nil, Bool.not_true,
      Bool.false_and, Bool.and_true, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    cases ok
    refine Makes.set (ws := []) ?_ _
    rcases Machine.lastReturn_cases u st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩
    · rw [eq]
      exact .none rfl rfl
    · rw [eq]
      exact Makes.drop (Makes.emit _ _ (silent (JoinWrites.endQuiet _ _))) _

/-- A member's control makes the writes `controlWrites` lists and no other
access. -/
theorem controlMakes (member : st.member = true) (named : st.id.isEmpty = false)
    (to : st.resultTo = none) (now : ctl.waits = false) (notEnd : ∀ k, ctl ≠ .atomicEnd k)
    (ok : applyControl env u st f fs ctl accs eff = .next v out) :
    Makes u v (controlWrites st.reached (u.counts f.origin) (env.inputs.hostWrites f.origin) f fs ctl) := by
  cases ctl
  case atomicEnd k => exact absurd rfl (notEnd k)
  case start => simp [Control.waits] at now
  case join => simp [Control.waits] at now
  case joinOne => simp [Control.waits] at now
  case close => simp [Control.waits] at now
  case atomicBegin => simp [Control.waits] at now
  case endExecution => simp [Control.waits] at now
  case ret results => exact returnMakes member named to ok
  case goto k =>
    simp only [applyControl] at ok
    cases ok
    exact .none rfl rfl
  case call entry args dests resume =>
    simp only [applyControl] at ok
    cases ok
    refine Makes.set (ws := []) (Makes.count (Makes.before (Makes.emit _ _
      (silent (bindSilent _ _))) ?_ ?_) _ _) _ <;> rfl
  case tail entry args rel =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    cases ok
    refine Makes.set (ws := []) (Makes.count (Makes.before (Makes.emit _ _
      (silent (bindSilent _ _))) ?_ ?_) _ _) _ <;> rfl
  case overlap members cells next =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
      refine Makes.set (ws := []) (Makes.noteLaunch
        (Makes.before (makesStarts _ _ _ _ _ _ _ _) ?_ ?_) _ _ _) _ <;> rfl
    · cases ok
      refine Makes.set (ws := []) (Makes.noteLaunch (Makes.trans (ws := []) (ws' := [])
        (Makes.before (makesInOrder _ _ _ _ _) ?_ ?_) (Makes.emit _ _ (silent fun a h => ?_))) _ _ _) _
      · rfl
      · rfl
      · obtain ⟨⟨g, p, args⟩, _, h⟩ := List.mem_flatMap.mp h
        exact bindSilent _ _ a h
  case create kind walk value dest next =>
    simp only [applyControl] at ok
    split at ok
    case h_2 => cases ok
    rename_i w made
    cases ok
    unfold create at made
    dsimp only at made
    refine Makes.set (Makes.count (Makes.trans
      (ws := [wr ⟨kind.root (f.origin, (u.counts f.origin).creations), []⟩])
      (Makes.before (Makes.emit _ _ fun a => ?_) ?_ ?_) (makesWrite made)) _ _) _
    · simp [wr]
    · rfl
    · rfl
  case share o dest next =>
    simp only [applyControl] at ok
    split at ok
    case h_2 => cases ok
    rename_i w made
    cases ok
    unfold share at made
    split at made
    case h_2 => cases made
    split at made
    case isFalse => cases made
    refine Makes.set (Makes.trans (ws := []) (Makes.before (Makes.emit _ _ (silent ?_)) ?_ ?_)
      (makesWrite made)) _
    · simp
    · rfl
    · rfl
  case scopeExit ends rel next =>
    simp only [applyControl] at ok
    split at ok
    case isFalse => cases ok
    cases ok
    refine Makes.set (ws := []) ?_ _
    split
    · exact .none rfl rfl
    · exact Makes.emit _ _ (silent (by simp))
  case host fn args waits dest writes next =>
    cases waits
    case true => simp [Control.waits] at now
    simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at ok
    split at ok
    · cases ok
    rename_i w pairs
    split at ok
    case h_2 => cases ok
    rename_i w' last
    cases ok
    refine Makes.set (Makes.trans (Makes.trans (ws := [])
      (Makes.before (Makes.emit _ _ (silent ?_)) ?_ ?_) (makesPairs _ pairs)) (makesWrite last)) _
    · simp
    · rfl
    · rfl
  case input dest next =>
    simp only [applyControl] at ok
    split at ok
    case h_2 => cases ok
    rename_i w made
    cases ok
    exact Makes.set (Makes.count (makesWrite made) _ _) _

theorem accessMember {a : Access} (stamp : WindowStamp) {evs : List RowEvent} :
    EvKind.access a ∈ stamp.kinds evs ↔ a ∈ (RowEvent.accesses evs).map stamp.access :=
  stamp.mem.trans List.mem_map.symm

variable {C Q : Type} [Code C P] {c : C}

/-- The accesses of a member's step that runs a row: those of the row, under its
stamp, and the writes of its control. -/
theorem rowAccesses {store : Store} {evs : List RowEvent} (record : m.record = true)
    (step : stepBy c env m y = some n) (look : m.strand? y = some st) (empty : st.pending = [])
    (mode : st.mode = .run) (frames : st.frames = f :: fs) (member : st.member = true)
    (named : st.id.isEmpty = false) (to : st.resultTo = none)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (now : ctl.waits = false) (notEnd : ∀ k, ctl ≠ .atomicEnd k) :
    ∃ stamp : WindowStamp, ∀ a : Access, (∃ e ∈ stepEvents m n, e.kind = .access a) ↔
      a ∈ (RowEvent.accesses evs).map stamp.access ++
        controlWrites st.reached (m.counts f.origin) (env.inputs.hostWrites f.origin) f fs ctl := by
  obtain ⟨stamp, windows, m₂, e, done, rfl⟩ := ReplaySteps.rowNextOfWith step look empty mode frames row
  refine ⟨stamp, fun a => ?_⟩
  have first : Makes m (m.afterStampedRow st.id store evs stamp) ((RowEvent.accesses evs).map stamp.access) := by
    rw [Machine.afterStampedRow_eq]
    have one : Makes m (({ m with store } : Machine P).emit st.id (stamp.kinds evs))
        ((RowEvent.accesses evs).map stamp.access) :=
      Makes.before (Makes.emit _ _ fun a => accessMember stamp) rfl rfl
    have two : Makes (({ m with store } : Machine P).emit st.id (stamp.kinds evs))
        ((({ m with store } : Machine P).emit st.id (stamp.kinds evs)).noteClaims (RowEvent.accesses evs)) [] :=
      .none (Machine.noteClaims_record _ _) (PlaceFrame.trace_note _ _)
    simpa only [List.append_nil] using one.trans two
  have second := controlMakes (st := { st with steps := st.steps + 1, windows }) member named to now notEnd done
  rw [ReplaySteps.stamped_counts] at second
  obtain ⟨_, es, trace, each⟩ := (first.trans second) record
  have events : stepEvents m (commit m₂ e) = es := LaunchAccesses.eventsOf trace
  rw [events]
  exact each a

/-! ## The cover of an actual row -/

variable {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
  {start m₁ m₂ : Machine P} {k l : MemberKey} {z w : StrandId}

/-- The views of the sites that enclose a member cover each access of the row
it runs next. -/
theorem rowCovered (facts : MemberFacts c env J V den T m) (running : m.ended = none)
    (mem : (y, k) ∈ m.members) (taken : k.taken = true)
    (pos : MemberPosition c env m y k st start n) (active : st.completed = false)
    (empty : st.pending = []) (step : stepBy c env m y = some m₁) {e : Event} {a : Access}
    (he : e ∈ stepEvents m m₁) (kind : e.kind = .access a) :
    ∃ after : Machine P, (∀ x ∈ start.members, x ∈ after.members) ∧ EnclosingCover V den after y a := by
  have hist := memberLineage C P Q c env J V den T m facts y k st start mem taken running
    pos.strand active pos.birth
  have place := (memberPlacesStable C P Q c env J V den T m facts y k st mem taken running active).1
    start n pos
  have agree := MemberParents.agreesNeeded facts hist pos place
  have solo := ReplaySides.soloFacts facts pos.birth running pos.alone
  obtain ⟨t, lookT, control, _⟩ := pos.control
  have emptyT := MemberRows.idle control empty
  have modeT : t.mode = .run := control.2.2.2.2.2.2.1
  have activeT : t.completed = false := control.2.1.symm.trans active
  obtain ⟨f, fs, framesT⟩ : ∃ f fs, t.frames = f :: fs := by
    cases framesT : t.frames with
    | cons f fs => exact ⟨f, fs, rfl⟩
    | nil =>
      have raw := stepStrand_row (c := c) solo.live lookT activeT (ReplayControl.soloRoom env n)
        emptyT modeT
      simp only [rowStep, framesT] at raw
      exact (solo.defined _ raw).elim
  have framesS : st.frames = f :: fs := control.1.trans framesT
  have reach : st.reach = t.reach := control.2.2.1
  obtain ⟨b', evs, ctl, after, run, stepN, needs⟩ :=
    Launch.soloStep solo.valid solo.live lookT activeT emptyT modeT framesT solo.defined solo.rows
  obtain ⟨now, _, _, notEnd⟩ := solo.rows _ _ _ _ _ _ lookT modeT emptyT framesT run.row
  obtain ⟨a', rowS, _⟩ := MemberRowRun.rowRuns _ run.row (fun x hx => agree _ (needs x hx))
  rw [← reach] at rowS
  have under : y <+: f.origin := by
    rw [← MemberRows.originAt pos.strand framesS]
    exact ObjectPlaces.originAlong (env' := env) facts.reached (.refl _) y
  have named : y.isEmpty = false := by
    cases h : y with
    | nil => exact (solo.nonroot h).elim
    | cons _ _ => rfl
  obtain ⟨stamp, seen⟩ := rowAccesses (FrameStep.inv_reaches facts.reached (FrameStep.inv_start c)).record step
    pos.strand empty control.2.2.2.2.2.1 framesS control.2.2.2.2.2.2.2.2.1 (by rw [pos.id]; exact named)
    control.2.2.2.2.2.2.2.2.2.2.1 rowS now notEnd
  have actual := (seen a).mp ⟨e, he, kind⟩
  have reached : st.reached = t.reached := by
    funext p
    unfold Strand.reached
    rw [reach]
  rw [reached, pos.counts _ under] at actual
  obtain ⟨other, alone⟩ := rowAccesses (env := env.solo) solo.frame.record stepN lookT emptyT modeT
    framesT control.2.2.2.2.2.2.2.2.2.1 (by rw [ReplaySteps.foundId lookT]; exact named)
    control.2.2.2.2.2.2.2.2.2.2.2 run.row now notEnd
  -- What the member does alone at the same place; only what the stamps note may differ.
  suffices ∃ b : Access, (∃ e ∈ stepEvents n after, e.kind = .access b) ∧
      ∀ m : Machine P, EnclosingCover V den m y b → EnclosingCover V den m y a by
    obtain ⟨b, ⟨e', he', kind'⟩, back⟩ := this
    have bind : MemberBindingsAgree m n st := fun f fs frames name =>
      place _ ⟨t, lookT, trivial, .inl ⟨f, fs, name, control.1.symm.trans frames, rfl⟩⟩
    obtain ⟨_, _, _, covers⟩ := PlaceSource.stepCovers facts hist pos bind stepN
    obtain ⟨members, cover, _⟩ := covers e' he' b kind'
    exact ⟨after, members, back after cover⟩
  rcases List.mem_append.mp actual with row | write
  · obtain ⟨raw, mem, rfl⟩ := List.mem_map.mp row
    exact ⟨other.access raw, (alone _).mpr (List.mem_append_left _ (List.mem_map_of_mem mem)), fun _ cover => cover⟩
  · exact ⟨a, (alone a).mpr (List.mem_append_right _ write), fun _ cover => cover⟩

/-! ## The members a launch lists -/

/-- A taken member at or above a strand was listed when the strand was there,
and so was each member of its site. -/
theorem listed (path : Reaches c env u m) :
    Reaches c env (Machine.start c) u → (∃ st, u.strand? y = some st) → (z, k) ∈ m.members →
    k.taken = true → z <+: y → (w, l) ∈ m.members → l.taken = true → k.origin = l.origin →
    k.site = l.site → (z, k) ∈ u.members ∧ (w, l) ∈ u.members := by
  induction path with
  | refl => exact fun _ _ mem _ _ mem' _ _ _ => ⟨mem, mem'⟩
  | step a b d src step _ ih =>
    intro reach here mem taken above mem' taken' origin site
    have grown := StrandTrace.grows reach step
    obtain ⟨inB, inB'⟩ := ih (reach.tail step) (grown.present _ here) mem taken above mem' taken' origin site
    have inA : (z, k) ∈ a.members := by
      by_cases old : (z, k) ∈ a.members
      · exact old
      · exfalso
        obtain ⟨b, _, before, _, starts⟩ := LaunchAccesses.bornAt reach step z k inB old taken
        have edge := starts.2.2.2.2.1
        obtain ⟨t, look⟩ := here
        have used := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).ids t
          (List.mem_of_find?_eq_some look)
        rw [ReplaySteps.foundId look] at used
        rw [edge, before] at above
        have := used _ _ above
        omega
    exact ⟨inA, LaunchAccesses.siblingListed reach step inA inB' taken taken' origin site⟩

/-! ## Two rows -/

/-- What one of the two members is: a taken member under the site's member `z`
that has not completed, owes nothing and runs rows. -/
structure RunsRow (m : Machine P) (z s : StrandId) (st : Strand P) : Prop where
  look : m.strand? s = some st
  key : ∃ k, (s, k) ∈ m.members ∧ k.taken = true
  under : z <+: s
  active : st.completed = false
  empty : st.pending = []
  mode : st.mode = .run

theorem RunsRow.covered (match' : MemberPrefixesMatch) (facts : MemberFacts c env J V den T m)
    (running : m.ended = none) {s : StrandId} (runs : RunsRow m z s st) (mem : (z, k) ∈ m.members)
    (taken : k.taken = true) (mem' : (w, l) ∈ m.members) (taken' : l.taken = true)
    (origin : k.origin = l.origin) (site : k.site = l.site) (step : stepBy c env m s = some m₁)
    {e : Event} {a : Access} (he : e ∈ stepEvents m m₁) (kind : e.kind = .access a) :
    ∃ after : Machine P, (w, l) ∈ after.members ∧ AccessCovered V den after z k a := by
  obtain ⟨key, inside, own⟩ := runs.key
  rcases match' C P Q c env J V den T m facts s key st inside own running runs.look runs.active with
    ⟨start, n, pos⟩ | ⟨b, ids, n, wait⟩
  · obtain ⟨after, members, cover⟩ := rowCovered facts running inside own pos runs.active runs.empty step
      he kind
    obtain ⟨before, s', reach, first, path, _, born, _⟩ := pos.birth
    have reached := reach.tail (s := .strand s') first
    obtain ⟨one, two⟩ := listed path reached (Birth.listed reached s key born own) mem taken runs.under
      mem' taken' origin site
    exact ⟨after, members _ two, cover z k (members _ one) taken runs.under⟩
  · have := wait.waiting
    rw [runs.mode] at this
    cases this

/-- Rows run at one machine under two members of a taken site make no two
overlapping accesses one of which writes, outside the value of a frozen object. -/
theorem rowsApart (match' : MemberPrefixesMatch) (facts : MemberFacts c env J V den T m)
    {V₁ : Views Q} {den₁ : Denotes Q} (facts₁ : MemberFacts c env J V₁ den₁ T m₁)
    (running : m.ended = none) {s t : StrandId} {x : Strand P} (runs : RunsRow m z s st)
    (runs' : RunsRow m w t x) (mem : (z, k) ∈ m.members) (mem' : (w, l) ∈ m.members)
    (taken : k.taken = true) (taken' : l.taken = true) (origin : k.origin = l.origin)
    (site : k.site = l.site) (ne : k.index ≠ l.index) (step : stepBy c env m s = some m₁)
    (step' : stepBy c env m t = some m₂) {e e' : Event} {a d : Access} (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents m m₂) (kind : e.kind = .access a) (kind' : e'.kind = .access d)
    (writing : a.writes = true ∨ d.writes = true) (plain : a.place.root.isFrozen = false) :
    d.place.overlaps a.place = false := by
  obtain ⟨n, memberR, covA⟩ := runs.covered match' facts running mem taken mem' taken' origin site step
    he kind
  obtain ⟨n', memberL, covD⟩ := runs'.covered match' facts running mem' taken' mem taken origin.symm
    site.symm step' he' kind'
  obtain ⟨b, launch, starts, starts'⟩ :=
    LaunchAccesses.sharedLaunch facts.reached mem mem' taken taken' origin site
  have kept := LaunchAccesses.keptAt facts.faithful.sites facts.permitted facts.faithful.names launch starts
  have launch₁ : b.Occurs c env m₁ := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := launch
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9.tail (s := .strand s) step⟩
  have far := (LaunchAccesses.rowNews facts₁.faithful.sites facts₁.permitted facts₁.faithful.names launch₁
    starts facts.reached step (.refl _) kept runs.look runs.under runs.empty).2 e he a kind
  exact JoinSiblingsApart.viewsApart facts.separation facts.faithful.positions facts.faithful.sites
    facts.permitted launch starts starts' ne memberR memberL covA covD writing
    (fun own cl hc both => far.1.resolve_left own cl hc both.1) plain

end MemberRowPairs
end Kernel
