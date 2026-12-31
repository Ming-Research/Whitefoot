module

public import Whitefoot.SoloOffsets
public import Whitefoot.StatementCover
public import Whitefoot.ConcurrencyProof.StrandOrigins

/-!
# A member's own way to one of its statements (PAR-1, PAR-2)

`SiteValue` asks one strand to run the whole member alone, so a site inside
the member runs in order there. Where the machine takes that site, a later
member of it can make its access although an earlier one never returns, and
no such run reaches the statement.

A visit (`Visits`) starts at the member's birth, as `SiteValue` does. At each
machine the strand that runs may take its next step alone, or launch a site
and go on as one of the members begun there. Both are ways to the statement:
a strand that runs the member in order reaches it by the first.

A function that a statement calls can reach the same position of the same
function with other values in its bindings. So the arrival, each offset read
and each launch entered ask that every frame of the strand is of the member's
own statements (`ownStatements`), and a member entered is one the statement
lies in, by its region. The strand that arrives descends from the member
(`Visits.under`). Where no inner site is entered and every read is of the
member's own statements, the values are those of `SiteValue` (`value_iff`).
-/

@[expose] public section


namespace Kernel

/-- The regions of the members inside the site's member that the statement
of a place lies in, the outermost first. -/
def SitePlace.nestedRegions (q : SitePlace) : List SPos :=
  (q.path.drop (q.depth + 1)).map SoloMember.region

namespace MemberVisit

/-- Whether no frame of a strand is of a function that a statement called, nor
of a launch outside every member. -/
def ownStatements (y : StrandId) (u : Machine SourcePt) : Bool :=
  (u.strand? y).any fun st => st.frames.all (·.point.memberRole)

/-- Whether a strand stands at the beginning of one of the member's own
statements. -/
def arrives (y : StrandId) (fn : String) (here : SPos) (u : Machine SourcePt) : Bool :=
  (rowFrame? u (.strand y)).any (fun g => g.point.fn == fn && g.point.pos == here && g.point.phase == 0) &&
    ownStatements y u

/-- What a strand reads of an offset where one of the member's own statements
evaluates it. A literal needs no strand. -/
def readAt (y : StrandId) (fn : String) (u : Machine SourcePt) (o : SiteOffset) : Option Nat :=
  if o matches .lit _ then offsetAt y fn u o
  else if ownStatements y u then offsetAt y fn u o
  else none

/-- What was read last of each offset, a machine later. -/
def seenOf (y : StrandId) (fn : String) (os : List SiteOffset) (u : Machine SourcePt) (seen : List (Option Nat)) :
    List (Option Nat) :=
  os.zipIdx.map fun (o, i) => (readAt y fn u o).or (seen[i]?.join)

/-- Whether a strand begins a member with one of the regions. -/
def beginsIn (fn : String) (regions : List SPos) (z : StrandId) (u : Machine SourcePt) : Bool :=
  (rowFrame? u (.strand z)).any fun g =>
    g.point.inside.any fun w => w.fn == fn && regions.contains w.region

/-- Strand `y`, in the member's own statements, launches a site of which `z`
begins a member that the statement lies in. The machine need not be one an
execution from the entry reaches. -/
structure Enters (c : Started SiteCode) (env : Env) (fn : String) (regions : List SPos)
    (u : Machine SourcePt) (y : StrandId) (v : Machine SourcePt) (z : StrandId) : Prop where
  own : ownStatements y u = true
  stands : (rowFrame? u (.strand y)).isSome = true
  step : stepBy c env u y = some v
  child : ∃ key : MemberKey, (z, key) ∈ v.members ∧ (z, key) ∉ u.members ∧ key.taken = true
  fresh : u.strand? z = none
  region : beginsIn fn regions z v = true

/-- The runs from a member's birth to a machine, by the strand that runs
last: what each offset read last, and the ledger. A launch steps the ledger as
any other step does, which hands the new member its references. -/
inductive Visits (c : Started SiteCode) (env : Env) (fn : String) (os : List SiteOffset) (regions : List SPos)
    (first : StrandId) (start : Machine SourcePt) (initial : Ledger) :
    StrandId → Machine SourcePt → List (Option Nat) → Ledger → Prop
  | start : Visits c env fn os regions first start initial first start (seenOf first fn os start []) initial
  | stay {y : StrandId} {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      Visits c env fn os regions first start initial y u seen L → stepBy c env.solo u y = some v →
      Visits c env fn os regions first start initial y v (seenOf y fn os v seen) (L.step c.code u (.strand y) v)
  | enter {y z : StrandId} {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      Visits c env fn os regions first start initial y u seen L → Enters c env fn regions u y v z →
      Visits c env fn os regions first start initial z v (seenOf z fn os v seen) (L.step c.code u (.strand y) v)

/-- The values the symbols of a place may have for member `k` of the site
launched at `m₀`, by a visit to the statement of the place. -/
def Value (c : Started SiteCode) (env : Env) (m₀ : Machine SourcePt) (f : Frame SourcePt) (k : Nat)
    (q : SitePlace) (v : Valuation) : Prop :=
  (∀ i o, q.offsets[i]? = some o → q.localOffset o = false →
    launchOffset (launchLedger c env m₀ f) f.act o = some (v (.at i))) ∧
  ∃ first start z u seen, MemberStarts c env m₀ f k first start ∧
    ∃ L, Visits c env q.fn q.offsets q.nestedRegions first start
      ((ledgerAt c env m₀).step c.code m₀ (.strand f.act.1) start) z u seen L ∧
      arrives z q.fn q.here u = true ∧
      ∀ i o, q.offsets[i]? = some o → q.localOffset o = true →
        memberOffset c.code.base.params c.code.base.source u L z seen i o = some (v (.at i))

variable {c : Started SiteCode} {env : Env} {fn : String} {os : List SiteOffset} {regions : List SPos}
  {first y z : StrandId} {start u v : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}

/-! ## The visits that enter no inner site -/

theorem memberRole_called {pt : SourcePt} (h : pt.memberRole = true) : pt.caller.isSome = true := by
  cases eq : pt.caller with
  | none => simp [SourcePt.memberRole, SourcePt.inside, SourcePt.callAct?, eq] at h
  | some _ => rfl

theorem own_called (h : ownStatements y u = true) :
    ∃ st, u.strand? y = some st ∧ st.frames.all (·.point.caller.isSome) = true := by
  obtain ⟨st, look, roles⟩ := (Option.any_eq_true _ _).mp h
  exact ⟨st, look, List.all_eq_true.mpr fun f mem => memberRole_called (List.all_eq_true.mp roles f mem)⟩

/-- An arrival is one that `SiteValue` takes. -/
theorem arrives_stands {here : SPos} (h : arrives y fn here u = true) : standsAt y fn here u = true := by
  obtain ⟨point, own⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨g, top, at_⟩ := (Option.any_eq_true _ _).mp point
  obtain ⟨st, look, called⟩ := own_called own
  have at_ : (g.point.fn == fn && g.point.pos == here && g.point.phase == 0) = true := at_
  unfold standsAt
  rw [top, look]
  simp only [Option.any_some, at_, called, Bool.and_self]

/-- In the member's own statements both readings of an offset agree. -/
theorem read_own (h : ownStatements y u = true) (o : SiteOffset) : offsetAt y fn u o = readAt y fn u o := by
  unfold readAt
  rw [h]
  split <;> rfl

theorem seen_eq (own : ∀ o ∈ os, offsetAt y fn u o = readAt y fn u o) :
    seenAt y fn os u seen = seenOf y fn os u seen := by
  unfold seenAt seenOf
  refine List.map_congr_left fun x mem => ?_
  obtain ⟨o, i⟩ := x
  have among : o ∈ os := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
  show (offsetAt y fn u o).or _ = (readAt y fn u o).or _
  rw [own o among]

/-- A run of the member by one strand that reads no offset in a function its
statements call. -/
inductive OwnSeen (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (os : List SiteOffset)
    (start : Machine SourcePt) (initial : Ledger) : Machine SourcePt → List (Option Nat) → Ledger → Prop
  | start : (∀ o ∈ os, offsetAt y fn start o = readAt y fn start o) →
      OwnSeen c env y fn os start initial start (seenAt y fn os start []) initial
  | step {u v : Machine SourcePt} {seen : List (Option Nat)} {L : Ledger} :
      OwnSeen c env y fn os start initial u seen L → stepBy c env.solo u y = some v →
      (∀ o ∈ os, offsetAt y fn v o = readAt y fn v o) →
      OwnSeen c env y fn os start initial v (seenAt y fn os v seen) (L.step c.code u (.strand y) v)

theorem OwnSeen.present (h : OwnSeen c env y fn os start initial u seen L) :
    OffsetsSeen c env y fn os start initial u seen L := by
  induction h with
  | start _ => exact .start
  | step _ edge _ ih => exact .step ih edge

/-- Every present run with that property is a visit, with the same values,
whatever inner sites the statement lies in. -/
theorem OwnSeen.visit (h : OwnSeen c env y fn os start initial u seen L) :
    Visits c env fn os regions y start initial y u seen L := by
  induction h with
  | start own =>
    rw [seen_eq own]
    exact .start
  | step _ edge own ih =>
    rw [seen_eq own]
    exact .stay ih edge

theorem visits_of_seen
    (own : ∀ u seen L, OffsetsSeen c env y fn os start initial u seen L →
      ∀ o ∈ os, offsetAt y fn u o = readAt y fn u o)
    (h : OffsetsSeen c env y fn os start initial u seen L) :
    OwnSeen c env y fn os start initial u seen L := by
  induction h with
  | start => exact .start (own _ _ _ .start)
  | step path edge ih => exact .step ih edge (own _ _ _ (.step path edge))

/-- With no region to enter there is no launch to enter. -/
theorem Enters.flat (e : Enters c env fn [] u y v z) : False := by
  obtain ⟨_, _, inside⟩ := (Option.any_eq_true _ _).mp e.region
  obtain ⟨_, _, both⟩ := (Option.any_eq_true _ _).mp inside
  exact Bool.false_ne_true (Bool.and_eq_true_iff.mp both).2

theorem seen_of_visits
    (own : ∀ u seen L, OffsetsSeen c env first fn os start initial u seen L →
      ∀ o ∈ os, offsetAt first fn u o = readAt first fn u o)
    (h : Visits c env fn os [] first start initial y u seen L) :
    y = first ∧ OffsetsSeen c env first fn os start initial u seen L := by
  induction h with
  | start =>
    refine ⟨rfl, ?_⟩
    rw [← seen_eq (own _ _ _ .start)]
    exact .start
  | stay _ edge ih =>
    obtain ⟨same, path⟩ := ih
    rw [same] at edge ⊢
    refine ⟨rfl, ?_⟩
    rw [← seen_eq (own _ _ _ (.step path edge))]
    exact .step path edge
  | enter _ e _ => exact e.flat.elim

/-- Where the statement lies in no inner member, and the member's strand reads
and arrives in its own statements alone, a visit gives what `SiteValue` gives. -/
theorem value_iff {m₀ : Machine SourcePt} {f : Frame SourcePt} {k : Nat} {q : SitePlace} {w : Valuation}
    (flat : q.nestedRegions = [])
    (own : ∀ y start, MemberStarts c env m₀ f k y start → ∀ u seen L,
      OffsetsSeen c env y q.fn q.offsets start
        ((ledgerAt c env m₀).step c.code m₀ (.strand f.act.1) start) u seen L →
      (∀ o ∈ q.offsets, offsetAt y q.fn u o = readAt y q.fn u o) ∧
        (standsAt y q.fn q.here u = true → arrives y q.fn q.here u = true)) :
    SiteValue c env m₀ f k q w ↔ Value c env m₀ f k q w := by
  constructor
  · rintro ⟨fixed, y, start, u, seen, born, L, path, here, values⟩
    have own := own y start born
    exact ⟨fixed, y, start, y, u, seen, born, L,
      (visits_of_seen (fun u seen L h => (own u seen L h).1) path).visit, (own u seen L path).2 here, values⟩
  · rintro ⟨fixed, y, start, z, u, seen, born, L, path, here, values⟩
    have own := own y start born
    rw [flat] at path
    obtain ⟨rfl, path⟩ := seen_of_visits (fun u seen L h => (own u seen L h).1) path
    exact ⟨fixed, _, start, u, seen, born, L, path, arrives_stands here, values⟩

/-! ## The strand that arrives -/

/-- The launch entered is one that `MemberStarts` names. -/
theorem Enters.starts (e : Enters c env fn regions u y v z) :
    ∃ g i, rowFrame? u (.strand y) = some g ∧ MemberStarts c env u g i z v := by
  obtain ⟨g, top⟩ := Option.isSome_iff_exists.mp e.stands
  obtain ⟨st, look, _⟩ := own_called e.own
  obtain ⟨key, mem, new, taken⟩ := e.child
  have id : st.id = y := Lineage.foundId look
  refine ⟨g, key.index, top, ⟨st, by rw [id]; exact look, ?_, by rw [id]; exact e.step⟩, key, mem, new, taken, rfl⟩
  simp only [rowFrame?, look, Option.bind_some] at top
  split at top
  · exact top
  · cases top

/-- What the origins of a machine's strands keep under any step, of the member
alone or of a launch: a visit's machines need not be reached from the entry. -/
def Sound (m : Machine SourcePt) : Prop := FrameStep.Inv m ∧ StrandOrigins.Everyone m

theorem Sound.of_reaches (h : Reaches c env (Machine.start c) u) : Sound u :=
  reaches_invariant (c := c) (env := env) (m₀ := Machine.start c) Sound
    ⟨FrameStep.inv_start c, StrandOrigins.everyone_start c⟩
    (fun _ _ _ _ h step => ⟨(FrameStep.stepAt_rel h.1 step).now, StrandOrigins.everyone_step h.1 h.2 step⟩) h

theorem Sound.step (h : Sound u) (step : stepBy c env u y = some v) : Sound v :=
  have at_ : stepAt c env u (.strand y) = some v := step
  ⟨(FrameStep.stepAt_rel h.1 at_).now, StrandOrigins.everyone_step h.1 h.2 at_⟩

/-- A member entered is numbered below the strand that launched it. -/
theorem Enters.under (e : Enters c env fn regions u y v z) (h : Sound u) : y <+: z := by
  have at_ : stepAt c env u (.strand y) = some v := e.step
  obtain ⟨_, top, _⟩ := (Option.any_eq_true _ _).mp e.region
  obtain ⟨t, look, _⟩ := Option.bind_eq_some_iff.mp top
  rcases StrandOrigins.moved h.1 h.2 at_ with bad | ⟨x, w, found, moved⟩
  · cases bad
  have found : u.strand? y = some x := found
  have ne : z ≠ y := by
    rintro rfl
    rw [e.fresh] at found
    cases found
  rcases moved.others z t ne look with old | ⟨_, j, _, eq⟩
  · rw [e.fresh] at old
    cases old
  · rw [eq]
    exact (((h.2 y x found).origin h.1 found).under).trans (List.prefix_append _ _)

/-- The strand that runs last is the member's or descends from it. -/
theorem Visits.under (path : Visits c env fn os regions first start initial y u seen L) (h : Sound start) :
    Sound u ∧ first <+: y := by
  induction path with
  | start => exact ⟨h, List.prefix_refl _⟩
  | stay _ edge ih => exact ⟨ih.1.step edge, ih.2⟩
  | enter _ e ih => exact ⟨ih.1.step e.step, ih.2.trans (e.under ih.1)⟩

/-- A strand that is not the member's own began in one of the regions, launched
from the member's own statements. -/
theorem Visits.entered (path : Visits c env fn os regions first start initial y u seen L) :
    y = first ∨ ∃ z a b, Enters c env fn regions a z b y := by
  induction path with
  | start => exact .inl rfl
  | stay _ _ ih => exact ih
  | enter _ e _ => exact .inr ⟨_, _, _, e⟩

/-! ## Visits by computation -/

/-- The members a strand's launch begins that the statement lies in. `own` is
the test of its frames. -/
def entering (own : StrandId → Machine SourcePt → Bool) (c : Started SiteCode) (env : Env) (fn : String)
    (regions : List SPos) (y : StrandId) (u : Machine SourcePt) : List (StrandId × Machine SourcePt) :=
  match stepBy c env u y with
  | none => []
  | some v =>
    if own y u && (rowFrame? u (.strand y)).isSome then
      (v.members.filter fun (z, k) => k.taken && !u.members.contains (z, k) && (u.strand? z).isNone &&
        beginsIn fn regions z v).map fun x => (x.1, v)
    else []

theorem entering_sound {x : StrandId × Machine SourcePt}
    (h : x ∈ entering ownStatements c env fn regions y u) : Enters c env fn regions u y x.2 x.1 := by
  unfold entering at h
  split at h
  · cases h
  · rename_i v step
    split at h
    · rename_i both
      obtain ⟨own, stands⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨⟨z, k⟩, mem, rfl⟩ := List.mem_map.mp h
      obtain ⟨listed, test⟩ := List.mem_filter.mp mem
      obtain ⟨rest, region⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨rest, fresh⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨taken, new⟩ := Bool.and_eq_true_iff.mp rest
      refine ⟨own, stands, step, ⟨k, listed, ?_, taken⟩, Option.isNone_iff_eq_none.mp fresh, region⟩
      intro old
      rw [List.contains_iff_mem.mpr old] at new
      cases new
    · cases h

/-- Where a visit is: the strand that runs, its machine, what it read and the
ledger. -/
structure Stage where
  strand : StrandId
  machine : Machine SourcePt
  seen : List (Option Nat)
  ledger : Ledger

/-- The machines one more step of a visit gives. -/
def Stage.next (own : StrandId → Machine SourcePt → Bool) (c : Started SiteCode) (env : Env) (fn : String)
    (os : List SiteOffset) (regions : List SPos) (a : Stage) : List Stage :=
  ((stepBy c env.solo a.machine a.strand).toList.map fun v =>
    Stage.mk a.strand v (seenOf a.strand fn os v a.seen) (a.ledger.step c.code a.machine (.strand a.strand) v)) ++
  (entering own c env fn regions a.strand a.machine).map fun x =>
    Stage.mk x.1 x.2 (seenOf x.1 fn os x.2 a.seen) (a.ledger.step c.code a.machine (.strand a.strand) x.2)

/-- Where the visits of at most so many steps are. -/
def stages (own : StrandId → Machine SourcePt → Bool) (c : Started SiteCode) (env : Env) (fn : String)
    (os : List SiteOffset) (regions : List SPos) : Nat → Stage → List Stage
  | 0, a => [a]
  | n + 1, a => a :: (a.next own c env fn os regions).flatMap (stages own c env fn os regions n)

theorem stages_sound {n : Nat} {a b : Stage}
    (path : Visits c env fn os regions first start initial a.strand a.machine a.seen a.ledger)
    (h : b ∈ stages ownStatements c env fn os regions n a) :
    Visits c env fn os regions first start initial b.strand b.machine b.seen b.ledger := by
  induction n generalizing a with
  | zero =>
    rw [List.mem_singleton.mp h]
    exact path
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | later
    · exact path
    · obtain ⟨d, mem, rest⟩ := List.mem_flatMap.mp later
      refine ih ?_ rest
      rcases List.mem_append.mp mem with stay | enter
      · obtain ⟨v, step, rfl⟩ := List.mem_map.mp stay
        exact .stay path (Option.mem_toList.mp step)
      · obtain ⟨x, entered, rfl⟩ := List.mem_map.mp enter
        exact .enter path (entering_sound entered)

#print axioms value_iff
#print axioms OwnSeen.visit
#print axioms Visits.under
#print axioms Visits.entered
#print axioms stages_sound

end MemberVisit

end Kernel
