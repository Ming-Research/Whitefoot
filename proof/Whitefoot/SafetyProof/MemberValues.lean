module

public import Whitefoot.SafetyProof.MemberRuns
public import Whitefoot.SoloReadSources
public import Whitefoot.SiteLaunch

/-!
# The value an offset is observed with [STATE-1, PAR-1, PAR-2]

A member's place has an offset that is the value of a binding where a statement
begins (`SiteOffset.value`). The machine's side of it is `offsetAt`, the number
the binding holds there. The judgment's side is `SiteOffset.value?`, a value the
state of that point names. `observed_value` says that they are one: where the
member's run has an arrival that reads the machine, the named value has the
observed number as its content, under a valuation that keeps what the member
began with. `last_observed` applies it to the observation kept at a later
machine, and names the prefix that made it. -/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof SiteSteps

/-! ## The value of a root -/

/-- **The value a state names for a root has the content the store has there.** -/
theorem root_value {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (hw : st.WellFormed = true) (cover : CoversUnder σ st a v) {r ver x : String} {p : Place} {h : Held}
    (root : st.rootVer r = some ver) (own : st.formal? r = none) (value : st.valueOf ver = some x)
    (at_ : a.place r = some p) (stored : a.store.get? p = some h) :
    contentIn (evalAll σ v st) x = some h := by
  have mem : (r, ver) ∈ st.roots := StateProof.mem_of_lookup _ root
  obtain ⟨q, place, agree⟩ := cover.2.2.2.1 _ mem
  obtain rfl := Option.some.inj (at_.symm.trans place)
  unfold RootAgreement at agree
  rw [own] at agree
  obtain ⟨content, typed, _⟩ := agree
  obtain ⟨ty, hty⟩ := tyOf_of_has (has_of_isVer (Growing.wf_rootVer hw _ mem))
  obtain ⟨n, _, _, _, path, read⟩ := Bounds.reads_value laws v hw (.inl ⟨rfl, value⟩) hty
  have same : ty = n.ty := Option.some.inj path
  have whole : readContent σ (evalAll σ v st) st.tyOf ver [] = some h := content.symm.trans stored
  have fits : inTypeRange σ h ty = true := inTypeRange_of_typedHeld (typed h ty stored hty)
  rw [read, whole, ← same]
  simp [Option.filter, fits]

/-! ## Along a member's path -/

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop} {row : List RowEntry} {alive : String → Prop}
  {id : ActId} {base : Option (Entered src)} {bound : List (String × Owned)} {loops : List (OpenLoop src)}
  {p : SPt} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop}

/-- Correspondence for one binding used by countIn. The logical store may
differ elsewhere, including at temporary copies of accumulated values. -/
def ReadsMachine (a : ArrivalAt (siteStateSetting src)) (u : Machine SourcePt) (g : Frame SourcePt)
    (r : String) : Prop :=
  ∃ p, a.place r = some p ∧ a.store.get? p = u.store.get? (memberBinding g r)

/-- Apply a comparison at the actual temporary only after identifying
both lookups. A redirected cell need not satisfy the second equation. -/
theorem ReadsMachine.of_lookup {a : ArrivalAt (siteStateSetting src)} {u : Machine SourcePt}
    {g : Frame SourcePt} {r : String} {loc : Place}
    (logical : a.place r = some loc) (physical : memberBinding g r = loc)
    (agree : a.store.get? loc = u.store.get? loc) : ReadsMachine a u g r :=
  ⟨loc, logical, by rw [physical]; exact agree⟩

/-- A comparison at the address used by a member row also supplies
the direct offset read when no copy covers this binding. Check the
entire redirect list, including copies inherited from outer members. -/
theorem ReadsMachine.of_unredirected {u : Machine SourcePt} {g : Frame SourcePt}
    {w : MemberAt} {r : String} {reach : StrandReach}
    (caller : g.point.caller = some (.member w))
    (logical : a.place r = some (memberBinding g r))
    (miss : reach.redirect.find? (fun (cell, _) => cell.covers (memberBinding g r)) = none)
    (agree : let loc := (w.place g.act (.binding g.act r)).redirectBy reach.redirect
             a.store.get? loc = u.store.get? loc) : ReadsMachine a u g r := by
  have home : w.place g.act (.binding g.act r) = memberBinding g r := by
    simp [MemberAt.place, Place.binding, memberBinding, caller]
  apply ReadsMachine.of_lookup logical rfl
  dsimp only at agree
  rw [home, Place.redirectBy, miss] at agree
  exact agree

#print axioms ReadsMachine.of_lookup
#print axioms ReadsMachine.of_unredirected

/-- Each observation at one arrival uses the same interpretation of
the state, even when several subscripts are read there. -/
theorem read_under {v : SValuation} {st : SiteState src} {u : Machine SourcePt} {y : StrandId}
    {fn r x : String} {here : SPos} {n : Nat} (laws : StateLaws (siteStateSetting src))
    (covered : SitePoint row alive st a prior v)
    (look : codeAt prm src f ms derive { fn, pos := here } = some st) (own : st.formal? r = none)
    (reads : ∀ s g rest, u.strand? y = some s → s.frames = g :: rest → ReadsMachine a u g r)
    (named : (SiteOffset.value r here).value? fn (siteStatesOf (soloCode prm src f ms) derive) = some x)
    (seen : offsetAt y fn u (.value r here) = some n) :
    ∃ z, contentIn (evalAll _ v st) x = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  obtain ⟨t, there, named⟩ := Option.bind_eq_some_iff.1 named
  obtain rfl := Option.some.inj (there.symm.trans look)
  obtain ⟨ver, root, value⟩ := Option.bind_eq_some_iff.1 named
  obtain ⟨s, strand, got⟩ := Option.bind_eq_some_iff.1 seen
  cases frames : s.frames with
  | nil => simp [frames] at got
  | cons g rest =>
    simp only [frames] at got
    split at got
    · obtain ⟨loc, place, store⟩ := reads s g rest strand frames
      unfold countIn at got
      split at got
      · rename_i z stored
        refine ⟨z, ?_, Option.some.inj got⟩
        exact root_value laws covered.measured.wf.wellFormed covered.measured.covered root own value
          place (store.trans stored)
      · cases got
    · cases got

/-- **What the machine observes of a binding is the content of the value the
judgment names there.** -/
theorem observed_value (G : RunGround prm src f ms derive D row alive base bound)
    (run : MemberRun prm src f ms derive D row alive id base p a prior loops) {u : Machine SourcePt} {y : StrandId}
    {fn r x : String} {here : SPos} {n : Nat} {st : SiteState src} (point : p = { fn, pos := here })
    (look : codeAt prm src f ms derive p = some st) (own : st.formal? r = none)
    (reads : ∀ s g rest, u.strand? y = some s → s.frames = g :: rest → ReadsMachine a u g r)
    (named : (SiteOffset.value r here).value? fn (siteStatesOf (soloCode prm src f ms) derive) = some x)
    (seen : offsetAt y fn u (.value r here) = some n) :
    ∃ v z, SitePoint row alive st a prior v ∧ Visited (soloCode prm src f ms) derive row alive base loops st v ∧
      contentIn (evalAll _ v st) x = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  subst point
  obtain ⟨v, covered, visited⟩ := run.point G look
  obtain ⟨z, content, number⟩ := read_under G.rules.laws covered look own reads named seen
  exact ⟨v, z, covered, visited, content, number⟩

/-- **The value kept of an offset was the content of the value the judgment names**, at
the last prefix that observed it. `stands` gives the member's run there. -/
theorem last_observed (G : RunGround prm src f ms derive D row alive base bound) {c : Started SiteCode} {env : Env}
    {y : StrandId} {fn r x : String} {here : SPos} {os : List SiteOffset} {start u : Machine SourcePt}
    {initial L : Ledger} {seen : List (Option Nat)} {i n : Nat} {st : SiteState src}
    (path : OffsetsSeen c env y fn os start initial u seen L) (hit : os[i]? = some (.value r here))
    (kept : seen[i]?.join = some n) (look : codeAt prm src f ms derive { fn, pos := here } = some st)
    (own : st.formal? r = none)
    (named : (SiteOffset.value r here).value? fn (siteStatesOf (soloCode prm src f ms) derive) = some x)
    (stands : ∀ w before l, OffsetsSeen c env y fn os start initial w before l →
      offsetAt y fn w (.value r here) = some n →
        ∃ a prior loops, MemberRun prm src f ms derive D row alive id base { fn, pos := here } a prior loops ∧
          ∀ s g rest, w.strand? y = some s → s.frames = g :: rest → ReadsMachine a w g r) :
    ∃ w before l a prior loops v z, OffsetsSeen c env y fn os start initial w before l ∧
      OffsetsSeen.Unchanged c env y fn (.value r here) w l u L ∧
      MemberRun prm src f ms derive D row alive id base { fn, pos := here } a prior loops ∧
      SitePoint row alive st a prior v ∧ Visited (soloCode prm src f ms) derive row alive base loops st v ∧
      contentIn (evalAll _ v st) x = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  obtain ⟨w, before, l, reached, found, rest⟩ := path.lastRead hit kept
  obtain ⟨a, prior, loops, run, reads⟩ := stands w before l reached found
  obtain ⟨v, z, covered, visited, content, number⟩ := observed_value G run rfl look own reads named found
  exact ⟨w, before, l, a, prior, loops, v, z, reached, rest, run, covered, visited, content, number⟩

/-! ## From individual transitions to a visit -/

variable {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String}
  {u : Machine SourcePt} {here : SPos} {x : EdgeCut src}

/-- What a direct observation sees. Pending cleanup can leave the next
statement visible before its row is ready. -/
def Visible (u : Machine SourcePt) (y : StrandId) (fn : String) (here : SPos) : Prop :=
  ∃ s g rest, u.strand? y = some s ∧ s.frames = g :: rest ∧
    s.frames.all (·.point.caller.isSome) = true ∧ g.point.fn = fn ∧ g.point.pos = here ∧ g.point.phase = 0

theorem visible_read {r : String} {n : Nat} (hit : offsetAt y fn u (.value r here) = some n) :
    Visible u y fn here := by
  obtain ⟨s, strand, hit⟩ := Option.bind_eq_some_iff.mp hit
  cases frames : s.frames with
  | nil => simp [frames] at hit
  | cons g rest =>
    simp only [frames] at hit
    split at hit
    · rename_i test
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      exact ⟨s, g, rest, strand, frames, by rw [frames]; exact test.1.1.1, test.1.1.2, test.1.2, test.2⟩
    · cases hit

theorem visible_here (hit : standsAt y fn here u = true) : Visible u y fn here := by
  obtain ⟨g, atFrame, test⟩ := (Option.any_eq_true _ _).mp hit
  simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at test
  obtain ⟨⟨⟨name, pos⟩, phase⟩, s, strand, callers⟩ := test
  simp only [rowFrame?, strand, Option.bind_some] at atFrame
  split at atFrame
  · cases frames : s.frames with
    | nil => simp [frames] at atFrame
    | cons h rest =>
      simp only [frames, List.head?_cons, Option.some.injEq] at atFrame
      subst h
      exact ⟨s, g, rest, strand, frames, callers, name, pos, phase⟩
  · cases atFrame

/-- At a member statement the control selects the symbolic point. A suspended
caller need not describe the callee's store. The activation used for the
bindings is the current frame's, including inside an in-order launch. -/
def Aligned (y : StrandId) (fn : String) (os : List SiteOffset)
    (u : Machine SourcePt) (x : EdgeCut src) : Prop :=
  ∀ pos, Visible u y fn pos → x.point = { fn, pos } ∧
    ∀ r (i n : Nat), os[i]? = some (.value r pos) → offsetAt y fn u (.value r pos) = some n →
      ∀ s g rest, u.strand? y = some s → s.frames = g :: rest → ReadsMachine x.arrival u g r

variable {m : Machine SourcePt} {g : Frame SourcePt} {k : Nat} {place : SitePlace} {history : Ledger}
  {e : Entered src}

/-- Reusing one cut for two visible activations forces the same
direct read. Changing the frame alone does not refresh the binder. -/
theorem Aligned.same_read {w : Machine SourcePt} {os : List SiteOffset} {i n n' : Nat} {r : String}
    (first : Aligned y fn os u x) (second : Aligned y fn os w x)
    (hit : os[i]? = some (.value r here))
    (read : offsetAt y fn u (.value r here) = some n)
    (again : offsetAt y fn w (.value r here) = some n') : n = n' := by
  have binding : ∀ (v : Machine SourcePt) (k : Nat), Aligned y fn os v x →
      offsetAt y fn v (.value r here) = some k →
      ∃ p z, x.arrival.place r = some p ∧
        x.arrival.store.get? p = some (.owned (.int 64 false z)) ∧ z.toNat = k := by
    intro v k aligned got
    have same := (aligned here (visible_read got)).2 r i k hit got
    obtain ⟨s, strand, got⟩ := Option.bind_eq_some_iff.1 got
    cases frames : s.frames with
    | nil => simp [frames] at got
    | cons g rest =>
      obtain ⟨p, loc, eq⟩ := same s g rest strand frames
      simp only [frames] at got
      split at got
      · unfold countIn at got
        split at got
        · rename_i z found
          exact ⟨p, z, loc, eq.trans found, Option.some.inj got⟩
        · cases got
      · cases got
  obtain ⟨p, z, loc, val, rfl⟩ := binding u n first read
  obtain ⟨q, t, other, stored, rfl⟩ := binding w n' second again
  cases Option.some.inj (loc.symm.trans other)
  cases val.symm.trans stored
  rfl

#print axioms Aligned.same_read

/-- One successful transition out of a specified cut. Support for its
actions is part of the segment, including each continuation taken. -/
def StepAt (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (os : List SiteOffset)
    (prm : RowParams) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry)
    (alive : String → Prop) (id : ActId) (e : Entered src)
    (localAt : Machine SourcePt → EdgeCut src → Prop)
    (u : Machine SourcePt) (x : EdgeCut src) : Prop :=
  ∀ w, stepBy c env.solo u y = some w →
    ∃ z, Segment prm src f ms derive D row alive id (some e) x z ∧
      localAt w z ∧ Aligned y fn os w z

/-- A local simulation on cuts. The transition only consumes the current
cut and a single successful equation. The auxiliary relation can retain
the caller while another frame executes. -/
def Advances (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (os : List SiteOffset)
    (prm : RowParams) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry)
    (alive : String → Prop) (id : ActId) (e : Entered src)
    (localAt : Machine SourcePt → EdgeCut src → Prop) : Prop :=
  ∀ u x, localAt u x → Aligned y fn os u x →
    StepAt c env y fn os prm f ms derive D row alive id e localAt u x

variable {os : List SiteOffset}

def EnteredCut (e : Entered src) : EdgeCut src := ⟨e.point, e.at_, e.prior, []⟩

/-- The ledger advances once per machine transition, independently of
the number of edges in its segment. This induction also applies at any
prefix with a successful read, without requiring a ready frame there. -/
theorem reached_cut (G : RunGround prm src f ms derive D row alive (some e) bound)
    {localAt : Machine SourcePt → EdgeCut src → Prop}
    (advance : Advances c env y fn os prm f ms derive D row alive id e localAt)
    {start : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}
    (birth : localAt start (EnteredCut e)) (aligned : Aligned y fn os start (EnteredCut e))
    (path : OffsetsSeen c env y fn os start initial u seen L) :
    ∃ z : EdgeCut src, z.Reached prm f ms derive D row alive id (some e) ∧
      localAt u z ∧ Aligned y fn os u z := by
  induction path with
  | start => exact ⟨EnteredCut e, MemberRun.begin_ rfl, birth, aligned⟩
  | step _ step ih =>
    obtain ⟨x, run, atX, matchX⟩ := ih
    obtain ⟨z, edges, atZ, matchZ⟩ := advance _ x atX matchX _ step
    exact ⟨z, edges.advance G run, atZ, matchZ⟩

/-- Recover the run needed by a read at a visible point, even when the
strand is not ready. -/
theorem visible_run (G : RunGround prm src f ms derive D row alive (some e) bound)
    {localAt : Machine SourcePt → EdgeCut src → Prop}
    (advance : Advances c env y fn os prm f ms derive D row alive id e localAt)
    {start : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}
    (birth : localAt start (EnteredCut e)) (aligned : Aligned y fn os start (EnteredCut e))
    (path : OffsetsSeen c env y fn os start initial u seen L) (visible : Visible u y fn here)
    : ∃ a prior loops, MemberRun prm src f ms derive D row alive id (some e) { fn, pos := here } a prior loops ∧
      ∀ r (i n : Nat), os[i]? = some (.value r here) → offsetAt y fn u (.value r here) = some n →
        ∀ s g rest, u.strand? y = some s → s.frames = g :: rest → ReadsMachine a u g r := by
  obtain ⟨z, run, _, same⟩ := reached_cut G advance birth aligned path
  obtain ⟨point, reads⟩ := same here visible
  rw [← point]
  exact ⟨_, _, _, run, reads⟩

/-- A visit and the last successful read use the same entry and the same
transition evidence. The read can precede the access by many steps. -/
theorem visit_read (G : RunGround prm src f ms derive D row alive (some e) bound)
    (visit : SoloOffset.Visit c env m g k place history)
    {localAt : Machine SourcePt → EdgeCut src → Prop}
    (advance : Advances c env visit.strand place.fn place.offsets prm f ms derive D row alive id e localAt)
    (birth : localAt visit.first (EnteredCut e))
    (aligned : Aligned visit.strand place.fn place.offsets visit.first (EnteredCut e))
    {st : SiteState src} {r name : String} {i n : Nat} {launch : Ledger}
    (hit : place.offsets[i]? = some (.value r here))
    (value : visit.observed launch i (.value r here) = some n)
    (look : codeAt prm src f ms derive { fn := place.fn, pos := here } = some st)
    (own : st.formal? r = none)
    (named : (SiteOffset.value r here).value? place.fn (siteStatesOf (soloCode prm src f ms) derive) = some name) :
    (∃ a prior loops, MemberRun prm src f ms derive D row alive id (some e)
      { fn := place.fn, pos := place.here } a prior loops ∧
      ∀ root (index number : Nat), place.offsets[index]? = some (.value root place.here) →
        offsetAt visit.strand place.fn visit.last (.value root place.here) = some number →
        ∀ s frame rest, visit.last.strand? visit.strand = some s → s.frames = frame :: rest →
          ReadsMachine a visit.last frame root) ∧
    ∃ w before l a prior loops v z,
      OffsetsSeen c env visit.strand place.fn place.offsets visit.first
        (history.handoff c.code m g visit.first) w before l ∧
      OffsetsSeen.Unchanged c env visit.strand place.fn (.value r here) w l visit.last visit.ledger ∧
      MemberRun prm src f ms derive D row alive id (some e) { fn := place.fn, pos := here } a prior loops ∧
      SitePoint row alive st a prior v ∧ Visited (soloCode prm src f ms) derive row alive (some e) loops st v ∧
      contentIn (evalAll _ v st) name = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  refine ⟨visible_run G advance birth aligned visit.path (visible_here visit.here), ?_⟩
  exact last_observed G visit.path hit value look own named fun _ _ _ path found => by
    obtain ⟨a, prior, loops, run, reads⟩ := visible_run G advance birth aligned path (visible_read found)
    exact ⟨a, prior, loops, run, reads r i n hit found⟩

/-- All successful direct observations at a visible point, with a
single valuation extending the one chosen before the member began.
Earlier observations at other points use their own prefixes. -/
theorem visible_values (G : RunGround prm src f ms derive D row alive (some e) bound)
    {localAt : Machine SourcePt → EdgeCut src → Prop}
    (advance : Advances c env y fn os prm f ms derive D row alive id e localAt)
    {start : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}
    (birth : localAt start (EnteredCut e)) (aligned : Aligned y fn os start (EnteredCut e))
    (path : OffsetsSeen c env y fn os start initial u seen L) (visible : Visible u y fn here)
    {st : SiteState src} (look : codeAt prm src f ms derive { fn, pos := here } = some st) :
    ∃ a prior loops v,
      MemberRun prm src f ms derive D row alive id (some e) { fn, pos := here } a prior loops ∧
      SitePoint row alive st a prior v ∧ Visited (soloCode prm src f ms) derive row alive (some e) loops st v ∧
      ∀ r x (i n : Nat), os[i]? = some (.value r here) → st.formal? r = none →
        (SiteOffset.value r here).value? fn (siteStatesOf (soloCode prm src f ms) derive) = some x →
        offsetAt y fn u (.value r here) = some n →
        ∃ z, contentIn (evalAll _ v st) x = some (.owned (.int 64 false z)) ∧ z.toNat = n := by
  obtain ⟨a, prior, loops, run, reads⟩ := visible_run G advance birth aligned path visible
  obtain ⟨v, covered, visits⟩ := run.point G look
  refine ⟨a, prior, loops, v, run, covered, visits, ?_⟩
  intro r x i n hit own named found
  exact read_under G.rules.laws covered look own (reads r i n hit found) named found

/-- Compare the valuations already selected for the two observations.
The codes, private binders and active loops may differ. -/
theorem shared_values {enter left right : SiteState src} {common v w : SValuation}
    {e₁ e₂ : Entered src} {a₁ a₂ : ArrivalAt (siteStateSetting src)}
    {prior₁ prior₂ : SValuation → Prop} {loops₁ loops₂ : List (OpenLoop src)}
    {c₁ c₂ : SrcCode (siteStateSetting src)} {d₁ d₂ : SiteState src → Obligation → Bool}
    {row₁ row₂ : List RowEntry} {alive₁ alive₂ : String → Prop}
    (wf : enter.WellFormed = true)
    (in₁ : ∀ n ∈ enter.nodes, n ∈ e₁.state.nodes) (in₂ : ∀ n ∈ enter.nodes, n ∈ e₂.state.nodes)
    (from₁ : KeepsInputs enter common e₁.value) (from₂ : KeepsInputs enter common e₂.value)
    (point₁ : SitePoint row₁ alive₁ left a₁ prior₁ v) (point₂ : SitePoint row₂ alive₂ right a₂ prior₂ w)
    (visits₁ : Visited c₁ d₁ row₁ alive₁ (some e₁) loops₁ left v)
    (visits₂ : Visited c₂ d₂ row₂ alive₂ (some e₂) loops₂ right w) :
    ∀ n ∈ enter.nodes, contentIn (evalAll _ v left) n.name = contentIn (evalAll _ w right) n.name := by
  obtain ⟨wf₁, sub₁, kept₁⟩ := visits₁.begun e₁ rfl
  obtain ⟨wf₂, sub₂, kept₂⟩ := visits₂.begun e₂ rfl
  exact members_share (m₁ := e₁) (m₂ := e₂) wf wf₁ wf₂ point₁.measured.wf.wellFormed
    point₂.measured.wf.wellFormed in₁ in₂ from₁ from₂ sub₁ sub₂ kept₁ kept₂

#print axioms shared_values
#print axioms visible_values
#print axioms read_under
#print axioms visit_read
#print axioms reached_cut
#print axioms visible_run

#print axioms root_value
#print axioms observed_value
#print axioms last_observed

end Kernel.SiteEdges

namespace Kernel.SiteEdges
open StateProof SiteSteps

variable {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {g : Frame SourcePt}
  {k l : Nat} {p q : SitePlace} {history : Ledger} {src : Source} {prm : RowParams} {f : SourceFn}

/-- A place splits its own path at its depth. This equality does not
identify its enclosing members with those of another place. -/
theorem place_states (prm : RowParams) (src : Source) (f : SourceFn) (p : SitePlace) :
    (SoloKey.of prm src p.key f).states.get =
      let code := withheldCode prm src f p.path p.withheld
      siteStatesOf code (siteDerivationFor src code) := by
  change (let code := withheldCode prm src f (p.path.take p.depth ++ p.path.drop p.depth) p.withheld
          siteStatesOf code (siteDerivationFor src code)) = _
  rw [List.take_append_drop]

/-- The pair uses the outer path stored by the pair for either side. -/
theorem pair_states (prm : RowParams) (src : Source) (s : SitePair) (side : Bool) :
    (SoloKey.of prm src (s.key side) s.f).states.get = s.states prm src side := by
  rfl

theorem place_lookup (prm : RowParams) (src : Source) (f : SourceFn) (p : SitePlace)
    (full : p.withheld = {}) (point : SPt) :
    (SoloKey.of prm src p.key f).states.get.lookup point =
      codeAt prm src f p.path (siteJudge prm src f p.path) point := by
  rw [place_states, full]
  simp only [withheldCode, SrcCode.withholding, ite_true, codeAt, siteJudge]

/-- Inputs for a visit in the code before any row or call withdrawal.
The two sides can have different point sets and loop entries. -/
structure AccessPath (prm : RowParams) (src : Source) (f : SourceFn)
    (a : SoloOffset.Visit c env m g k p history) where
  entry : Entered src
  row : List RowEntry
  alive : String → Prop
  domain : SPt → Prop
  bound : List (String × Owned)
  ground : RunGround prm src f p.path (siteJudge prm src f p.path) domain row alive (some entry) bound
  localAt : Machine SourcePt → EdgeCut src → Prop
  advance : Advances c env a.strand p.fn p.offsets prm f p.path (siteJudge prm src f p.path)
    domain row alive (a.strand, 0) entry localAt
  birth : localAt a.first (EnteredCut entry)
  aligned : Aligned a.strand p.fn p.offsets a.first (EnteredCut entry)

variable {a : SoloOffset.Visit c env m g k p history} {b : SoloOffset.Visit c env m g l q history}

/-- The same valuation serves the run, its active loops and every direct
read at the final visible point. This projection needs no second member. -/
def AccessPath.AtAccess (h : AccessPath prm src f a) (st : SiteState src) (v : SValuation) : Prop :=
  ∃ arrival prior loops,
    MemberRun prm src f p.path (siteJudge prm src f p.path) h.domain h.row h.alive
      (a.strand, 0) (some h.entry) { fn := p.fn, pos := p.here } arrival prior loops ∧
    SitePoint h.row h.alive st arrival prior v ∧
    Visited (soloCode prm src f p.path) (siteJudge prm src f p.path) h.row h.alive
      (some h.entry) loops st v ∧
    ∀ r x (i n : Nat), p.offsets[i]? = some (.value r p.here) → st.formal? r = none →
      (SiteOffset.value r p.here).value? p.fn
        (siteStatesOf (soloCode prm src f p.path) (siteJudge prm src f p.path)) = some x →
      offsetAt a.strand p.fn a.last (.value r p.here) = some n →
      (∀ launch, a.observed launch i (.value r p.here) = some n) ∧
      ∃ z, contentIn (evalAll _ v st) x = some (.owned (.int 64 false z)) ∧ z.toNat = n

theorem AccessPath.access (h : AccessPath prm src f a) {st : SiteState src}
    (look : codeAt prm src f p.path (siteJudge prm src f p.path) { fn := p.fn, pos := p.here } = some st) :
    ∃ v, h.AtAccess st v := by
  obtain ⟨arrival, prior, loops, v, run, point, visits, reads⟩ :=
    visible_values h.ground h.advance h.birth h.aligned a.path (visible_here a.here) look
  refine ⟨v, arrival, prior, loops, run, point, visits, ?_⟩
  intro r x i n hit own named now
  exact ⟨fun _ => a.path.current hit now, reads r x i n hit own named now⟩

/-- Keep both indexed births, the common ledger after handoff and the
values chosen at the two accesses. Only nodes before the private entries
are compared. -/
theorem paired_access (reach : Reaches c env (Machine.start c) m)
    (left : AccessPath prm src f a) (right : AccessPath prm src f b)
    {enter s t : SiteState src} {common : SValuation}
    (wf : enter.WellFormed = true)
    (in₁ : ∀ n ∈ enter.nodes, n ∈ left.entry.state.nodes)
    (in₂ : ∀ n ∈ enter.nodes, n ∈ right.entry.state.nodes)
    (from₁ : KeepsInputs enter common left.entry.value) (from₂ : KeepsInputs enter common right.entry.value)
    (full₁ : p.withheld = {}) (full₂ : q.withheld = {})
    (look₁ : (SoloKey.of prm src p.key f).states.get.lookup { fn := p.fn, pos := p.here } = some s)
    (look₂ : (SoloKey.of prm src q.key f).states.get.lookup { fn := q.fn, pos := q.here } = some t) :
    ∃ (ka kb : MemberKey) (v w : SValuation), ka.index = k ∧ kb.index = l ∧
      MemberEntry.Entry a.first a.strand ka ∧ MemberEntry.Entry a.first b.strand kb ∧ a.first = b.first ∧
      OffsetsSeen c env a.strand p.fn p.offsets a.first (history.handoff c.code m g a.first)
        a.last a.seen a.ledger ∧
      OffsetsSeen c env b.strand q.fn q.offsets a.first (history.handoff c.code m g a.first)
        b.last b.seen b.ledger ∧
      left.AtAccess s v ∧ right.AtAccess t w ∧
      ∀ n ∈ enter.nodes, contentIn (evalAll _ v s) n.name = contentIn (evalAll _ w t) n.name := by
  have same := a.same_first reach b
  rw [place_lookup prm src f p full₁] at look₁
  rw [place_lookup prm src f q full₂] at look₂
  obtain ⟨ka, ia, ea, _⟩ := a.begins.entryAt reach
  obtain ⟨kb, ib, eb, _⟩ := b.begins.entryAt reach
  obtain ⟨v, hv⟩ := left.access look₁
  obtain ⟨w, hw⟩ := right.access look₂
  refine ⟨ka, kb, v, w, ia, ib, ea, same.symm ▸ eb, same, a.path, ?_, hv, hw, ?_⟩
  · rw [same]
    exact b.path
  · obtain ⟨_, _, _, _, point₁, visits₁, _⟩ := hv
    obtain ⟨_, _, _, _, point₂, visits₂, _⟩ := hw
    exact shared_values wf in₁ in₂ from₁ from₂ point₁ point₂ visits₁ visits₂

#print axioms paired_access
end Kernel.SiteEdges

namespace Kernel.SiteEdges
open StateProof SiteSteps

/-- An ordered group can install several activations on one strand.
Derive all inner entries from one saved preheader run. The activation
selects the private binder. The parent's loop visits survive separately
from the fresh list of loops inside the child. -/
theorem MemberRun.nested {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember}
    {derive : SiteState src → Obligation → Bool} {D : SPt → Prop} {row : List RowEntry}
    {alive : String → Prop} {id : ActId} {base : Option (Entered src)} {bound : List (String × Owned)}
    {p q : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st start : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {loops : List (OpenLoop src)}
    (G : RunGround prm src f ms derive D row alive base bound)
    (parent : MemberRun prm src f ms derive D row alive id base p a prior loops)
    (look : codeAt prm src f ms derive p = some st)
    (into : SymCode.into (soloCode prm src f ms) q = .header p acts (alone info))
    (stated : codeAt prm src f ms derive q = some start)
    (taken : SiteSteps.SiteEdge row id st acts a b prior out) {n : Counted} {lower upper : Int}
    (range : CountedRange derive (siteActs st acts) b info n lower upper) (region : SPt → Prop) :
    ∃ v, CoversUnder _ (siteActs st acts) b v ∧
      ∀ (y : StrandId) (z : Int), FreshPlacement (siteActs st acts) b (.binding (y,0) n.root) →
        lower ≤ z → z < upper → 0 ≤ z → z < 2^64 →
        ∃ w, let child : Entered src :=
              ⟨q, start, launchedAt b y n.root z, FromLaunch (siteActs st acts) b out, w, region⟩
          KeepsInputs (siteActs st acts) v w ∧
          Visited (soloCode prm src f ms) derive row alive base loops start w ∧
          RunGround prm src f ms derive D row alive (some child) bound ∧
          MemberRun prm src f ms derive D row alive (y,0) (some child) q child.at_ child.prior [] := by
  obtain ⟨v, wf, covered, visits, entries⟩ :=
    iteration_entries_from G.rules G.formed.listed.once G.checks stated into look parent.run G.begun taken range
  refine ⟨v, covered, fun y z fresh low high zero limit => ?_⟩
  obtain ⟨w, _, _, kept, point, sub⟩ := entries y z fresh low high zero limit
  let child : Entered src :=
    ⟨q, start, launchedAt b y n.root z, FromLaunch (siteActs st acts) b out, w, region⟩
  have ground : RunGround prm src f ms derive D row alive (some child) bound := by
    refine ⟨G.reads, G.rules, G.listed, G.flat, G.starts, G.runs, G.formed, G.checks, ?_⟩
    intro m eq
    cases Option.some.inj eq
    exact ⟨stated, point⟩
  exact ⟨w, kept, visits.onward wf sub kept, ground, MemberRun.begin_ (m := child) rfl⟩

#print axioms MemberRun.nested
end Kernel.SiteEdges
