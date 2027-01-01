module

public import Whitefoot.ConcurrencyProof.StrandTrace
public import Whitefoot.ConcurrencyProof.LaunchAccesses
public import Whitefoot.ConcurrencyProof.MemberLineage
public import Whitefoot.ConcurrencyProof.Separation
public import Whitefoot.ConcurrencyProof.StepActs
public import Whitefoot.HappensBefore
public import Whitefoot.OwnProofs.ConstantsKept

/-!
# The orders between strands and on bindings (#1930)

Proves `StrandsOrdered`, `ActivationsOrdered` and `BindingsOrdered`.

Two strands are compared by climbing from starter to starter (`Under`), from
what the trace holds of each member (`StrandTrace.Log`). The climb from each
ends at a context. If the two contexts differ, one of them contains one strand
and not the other. If they are one, either a strand is above the other or two
members of one starter are, and the starter's trace orders the two members'
strands, unless they are siblings at a site whose permission was taken.

On a binding, `StartedStrandIsolated` and `PermissionSeparates` exclude the two
cases without an order. No access writes a named constant
(`reaches_spares_constants`). An activation a step begins is reached from the
strand that steps or from the context it starts, so what the strand used
before comes first.
-/

@[expose] public section


namespace Kernel
namespace StrandOrder

open Lineage HeldLive StrandTrace

variable {P : Type} {m : Machine P} {c r s t v w x : StrandId} {st : Strand P} {i j k l : Nat}
  {a b e e' : Event} {tr : Array Event}

/-! ## The orders used -/

theorem direct_hb (h : direct tr i j = true) : HappensBefore tr i j :=
  (hb_iff_transGen tr i j).2 (.single h)

theorem hb_lt (h : HappensBefore tr i j) : i < j :=
  (transGen_lt ((hb_iff_transGen tr i j).1 h)).1

theorem hb_trans (h : HappensBefore tr i j) (h' : HappensBefore tr j k) : HappensBefore tr i k :=
  (happensBeforeStrict tr i j k).2 h h'

/-- A use is not the host's termination. -/
theorem live_of {k : EvKind} (use : k.isUse = true) (v : Held) : k ≠ .hostTermination v := by
  rintro rfl
  cases use

/-- Events of one strand. -/
theorem same_hb (lt : i < j) (hi : tr[i]? = some a) (hj : tr[j]? = some b) (eq : a.strand = b.strand) :
    HappensBefore tr i j :=
  direct_hb (by simp [direct, hi, hj, lt, eq])

/-- A start, and an event of the strand it starts. -/
theorem start_hb (lt : i < j) (hi : tr[i]? = some a) (hj : tr[j]? = some b) (kind : a.kind = .start w)
    (eq : b.strand = w) : HappensBefore tr i j :=
  direct_hb (by simp [direct, hi, hj, lt, kind, eq])

/-- An event of a strand, and the join of the strand. -/
theorem join_hb (lt : i < j) (hi : tr[i]? = some a) (hj : tr[j]? = some b) (kind : b.kind = .join w)
    (eq : a.strand = w) : HappensBefore tr i j :=
  direct_hb (by simp [direct, hi, hj, lt, kind, eq])

/-! ## Climbing from a member to its starter -/

/-- Strand `t` is `c`, or a member whose starter is under `c`. -/
inductive Under (m : Machine P) (c : StrandId) : StrandId → Prop where
  | self : Under m c c
  | member {t : StrandId} {st : Strand P} : m.strand? t = some st → st.member = true →
      Under m c st.starter → Under m c t

theorem Under.pre (log : Log m) (h : Under m c t) : c <+: t := by
  induction h with
  | self => exact Lineage.self c
  | member look is _ ih =>
    obtain ⟨o, j, rfl, own⟩ := log.parent look is
    exact chain (chain ih own.under) ⟨[j], rfl⟩

/-- A context that contains a strand contains each strand it is under. -/
theorem Under.above (log : Log m) (h : Under m c t) (context : IsContext m x) (pre : x <+: t) : x <+: c := by
  induction h with
  | self => exact pre
  | member look is _ ih =>
    obtain ⟨o, j, rfl, own⟩ := log.parent look is
    obtain ⟨y, hy, no⟩ := context
    rcases lastChild pre with sub | rfl
    · exact ih (own.longest x ⟨y, hy⟩ sub)
    · cases Option.some.inj (hy.symm.trans look)
      rw [is] at no
      cases no

/-- The climb from a strand ends at a context. -/
theorem top (log : Log m) (n : Nat) (t : StrandId) (short : t.length ≤ n) (here : Present m t) :
    ∃ c, IsContext m c ∧ Under m c t := by
  induction n generalizing t with
  | zero =>
    obtain ⟨st, look⟩ := here
    cases is : st.member with
    | false => exact ⟨t, ⟨st, look, is⟩, .self⟩
    | true =>
      have := (log.apart look is).2.2
      omega
  | succ n ih =>
    obtain ⟨st, look⟩ := here
    cases is : st.member with
    | false => exact ⟨t, ⟨st, look, is⟩, .self⟩
    | true =>
      obtain ⟨_, ne, less⟩ := log.apart look is
      obtain ⟨k, e, b⟩ := log.begun t st look ne
      obtain ⟨c, context, under⟩ := ih st.starter (by omega) (b.starter is ▸ log.known k e b.here)
      exact ⟨c, context, .member look is under⟩

/-- A strand under `r` is `r` or under a member that `r` started. -/
theorem Under.child (h : Under m r t) :
    t = r ∨ ∃ w st, m.strand? w = some st ∧ st.member = true ∧ st.starter = r ∧ Under m w t := by
  induction h with
  | self => exact .inl rfl
  | @member t st look is _ ih =>
    rcases ih with eq | ⟨w, y, hy, isw, starter, under⟩
    · exact .inr ⟨t, st, look, is, eq, .self⟩
    · exact .inr ⟨w, y, hy, isw, starter, .member look is under⟩

/-- Of two strands under one, one is under the other, or they are under two
members of one starter. -/
theorem Under.fork (h : Under m c s) (h' : Under m c t) :
    Under m s t ∨ Under m t s ∨ ∃ w w' st st', w ≠ w' ∧ m.strand? w = some st ∧ st.member = true ∧
      m.strand? w' = some st' ∧ st'.member = true ∧ st.starter = st'.starter ∧ Under m w s ∧ Under m w' t := by
  induction h with
  | self => exact .inl h'
  | @member s st look is _ ih =>
    rcases ih with down | up | ⟨w, w', y, y', ne, hy, isw, hy', isw', eq, under, under'⟩
    · rcases down.child with rfl | ⟨w', y', hy', isw', eq, under'⟩
      · exact .inr (.inl (.member look is .self))
      · by_cases same : w' = s
        · exact .inl (same ▸ under')
        · exact .inr (.inr ⟨s, w', st, y', Ne.symm same, look, is, hy', isw', eq.symm, .self, under'⟩)
    · exact .inr (.inl (.member look is up))
    · exact .inr (.inr ⟨w, w', y, y', ne, hy, isw, hy', isw', eq, .member look is under, under'⟩)

/-- The start of a strand happens before every event of a strand whose id it
prefixes: each of them is started from an origin the one above it owns. -/
theorem down (log : Log m) (here : Present m w) (hk : m.trace[k]? = some e) (kind : e.kind = .start w)
    (later : ∀ i d, m.trace[i]? = some d → d.strand = w → k < i) (size : Nat) :
    ∀ (j : Nat) (e' : Event), e'.strand.length ≤ size → m.trace[j]? = some e' → w <+: e'.strand →
      HappensBefore m.trace k j := by
  induction size with
  | zero =>
    intro j e' short hj pre
    have eq := equal pre (by omega)
    exact start_hb (later j e' hj eq.symm) hk hj kind eq.symm
  | succ size ih =>
    intro j e' short hj pre
    by_cases eq : w = e'.strand
    · exact start_hb (later j e' hj eq.symm) hk hj kind eq.symm
    · obtain ⟨st, look⟩ := log.known j e' hj
      have ne : e'.strand ≠ [] := by
        intro nil
        rw [nil] at pre eq
        exact eq (List.prefix_nil.mp pre)
      obtain ⟨k', d, b⟩ := log.begun _ st look ne
      obtain ⟨q, id⟩ := b.child
      have own := log.homes k' d b.here fun v h => by
        rw [b.kind] at h
        cases h
      have above : w <+: d.strand := by
        rcases lastChild (id ▸ pre) with sub | same
        · exact own.longest w here sub
        · exact absurd (same.trans id.symm) eq
      have less : d.strand.length < e'.strand.length := by
        have := lengthLe own.under
        have := congrArg List.length id
        simp at this
        omega
      exact hb_trans (ih k' d (by omega) b.here above) (start_hb (b.later j e' hj rfl) b.here hj b.kind rfl)

theorem Under.down (log : Log m) (h : Under m w t) (look : m.strand? w = some st) (b : Begin m w st k e)
    (hj : m.trace[j]? = some e') (eq : e'.strand = t) : HappensBefore m.trace k j :=
  StrandOrder.down log ⟨st, look⟩ b.here b.kind b.later _ j e' (Nat.le_refl _) hj (eq ▸ h.pre log)

/-- Where a completed strand was joined, each strand under it has completed,
and each event of such a strand happens before the join. -/
theorem Under.up (log : Log m) (h : Under m w t) (look : m.strand? w = some st) (done : st.completed = true)
    (hl : m.trace[l]? = some b) (kind : b.kind = .join w)
    (last : ∀ i e, m.trace[i]? = some e → e.strand = w → i < l) :
    (∀ y, m.strand? t = some y → y.completed = true) ∧
      ∀ i e, m.trace[i]? = some e → e.strand = t → HappensBefore m.trace i l := by
  induction h with
  | self =>
    refine ⟨fun y hy => ?_, fun i e hi eq => join_hb (last i e hi eq) hi hl kind eq⟩
    cases Option.some.inj (hy.symm.trans look)
    exact done
  | @member t y hy is _ ih =>
    obtain ⟨k, d, b'⟩ := log.begun t y hy (log.apart hy is).2.1
    rcases b'.span is with ⟨⟨p, hp, active, _⟩, _⟩ | ⟨completed, l', d', _, hl', ds, dk, last', _⟩
    · have := ih.1 p hp
      rw [active] at this
      cases this
    · refine ⟨fun z hz => ?_, fun i e hi eq => ?_⟩
      · cases Option.some.inj (hz.symm.trans hy)
        exact completed
      · exact hb_trans (join_hb (last' i e hi eq) hi hl' dk eq) (ih.2 l' d' hl' ds)

/-! ## A starter and its member -/

/-- An event of a member's starter after the member's start is beside the
member, or is its join, or comes after its join. -/
theorem after (is : st.member = true) (bg : Begin m w st k b)
    (lt : k < i) (hi : m.trace[i]? = some e) (eq : e.strand = st.starter) :
    Beside m w e.kind ∨ st.completed = true ∧ ∃ l d, m.trace[l]? = some d ∧ d.strand = st.starter ∧
      d.kind = .join w ∧ (∀ i e, m.trace[i]? = some e → e.strand = w → i < l) ∧ l < i := by
  rcases bg.span is with ⟨_, idle⟩ | ⟨completed, l, d, _, hl, ds, dk, last, idle⟩
  · exact .inl (idle i e lt trivial hi eq)
  · rcases Nat.lt_trichotomy i l with less | rfl | more
    · exact .inl (idle i e lt less hi eq)
    · cases Option.some.inj (hi.symm.trans hl)
      rw [dk]
      exact .inl beside_join
    · exact .inr ⟨completed, l, d, hl, ds, dk, last, more⟩

/-- A use of a strand and an event of a strand under a member it started are
ordered as they come. -/
theorem nested (log : Log m) (look : m.strand? w = some st) (is : st.member = true) (under : Under m w t)
    (hi : m.trace[i]? = some e) (hj : m.trace[j]? = some e') (use : e.kind.isUse = true)
    (own : e.strand = st.starter) (eq : e'.strand = t) :
    (i < j → HappensBefore m.trace i j) ∧ (j < i → HappensBefore m.trace j i) := by
  obtain ⟨k, d, b⟩ := log.begun w st look (log.apart look is).2.1
  have low := under.down log look b hj eq
  rcases Nat.lt_trichotomy i k with less | rfl | more
  · have := hb_lt low
    exact ⟨fun _ => hb_trans (same_hb less hi b.here (own.trans (b.starter is).symm)) low, fun _ => by omega⟩
  · cases Option.some.inj (hi.symm.trans b.here)
    rw [b.kind] at use
    cases use
  · rcases after is b more hi own with beside | ⟨done, l, d', hl, ds, dk, last, past⟩
    · rw [beside.1] at use
      cases use
    · have high := (under.up log look done hl dk last).2 j e' hj eq
      have := hb_lt high
      exact ⟨fun _ => by omega, fun _ => hb_trans high (same_hb past hl hi (ds.trans own.symm))⟩

/-- Two members of one starter are siblings at a taken site, or the events
under the one started first come before those under the other. -/
theorem abreast (log : Log m) {st' : Strand P} {w' : StrandId} (ne : w ≠ w')
    (look : m.strand? w = some st) (is : st.member = true) (look' : m.strand? w' = some st')
    (is' : st'.member = true) (starter : st.starter = st'.starter) (bg : Begin m w st k b)
    (bg' : Begin m w' st' l a) (lt : k < l) (under : Under m w s) (under' : Under m w' t) :
    Siblings m w' w ∨ ∀ i j e e', m.trace[i]? = some e → m.trace[j]? = some e' → e.strand = s →
      e'.strand = t → HappensBefore m.trace i j := by
  have own : a.strand = st.starter := (bg'.starter is').trans starter.symm
  rcases after is bg lt bg'.here own with beside | ⟨done, q, d, hq, ds, dk, last, past⟩
  · rcases beside.2 w' bg'.kind with eq | siblings
    · exact absurd eq.symm ne
    · exact .inl siblings
  · refine .inr fun i j e e' hi hj eq eq' => ?_
    exact hb_trans ((under.up log look done hq dk last).2 i e hi eq)
      (hb_trans (same_hb past hq bg'.here (ds.trans own.symm)) (under'.down log look' bg' hj eq'))

theorem apart_of (log : Log m) (siblings : Siblings m w v) (under : Under m w s) (under' : Under m v t)
    (hi : m.trace[i]? = some e) (hj : m.trace[j]? = some e') (use : e.kind.isUse = true)
    (use' : e'.kind.isUse = true) (eq : e.strand = s) (eq' : e'.strand = t) :
    Apart m e.origin e'.origin := by
  obtain ⟨k, k', hk, hk', taken, taken', origin, site, index⟩ := siblings
  exact ⟨k, k', ⟨w, chain (eq ▸ under.pre log) (log.homes i e hi (live_of use)).under, hk⟩,
    ⟨v, chain (eq' ▸ under'.pre log) (log.homes j e' hj (live_of use')).under, hk'⟩, taken, taken', origin, site, index⟩

/-! ## Two uses -/

theorem ordered (log : Log m) (lt : i < j) (hi : m.trace[i]? = some e) (hj : m.trace[j]? = some e')
    (use : e.kind.isUse = true) (use' : e'.kind.isUse = true) :
    HappensBefore m.trace i j ∨
      (∃ x, x ≠ [] ∧ IsContext m x ∧ ¬ (x <+: e.strand ↔ x <+: e'.strand)) ∨
      Apart m e.origin e'.origin := by
  obtain ⟨c, context, above⟩ := top log _ e.strand (Nat.le_refl _) (log.known i e hi)
  obtain ⟨c', context', above'⟩ := top log _ e'.strand (Nat.le_refl _) (log.known j e' hj)
  by_cases one : c = c'
  · subst one
    rcases above.fork above' with down | up | ⟨w, w', st, st', ne, look, is, look', is', starter, under, under'⟩
    · rcases down.child with eq | ⟨w, st, look, is, starter, under⟩
      · exact .inl (same_hb lt hi hj eq.symm)
      · exact .inl ((nested log look is under hi hj use starter.symm rfl).1 lt)
    · rcases up.child with eq | ⟨w, st, look, is, starter, under⟩
      · exact .inl (same_hb lt hi hj eq)
      · exact .inl ((nested log look is under hj hi use' starter.symm rfl).2 lt)
    · obtain ⟨k, d, b⟩ := log.begun w st look (log.apart look is).2.1
      obtain ⟨k', d', b'⟩ := log.begun w' st' look' (log.apart look' is').2.1
      rcases Nat.lt_trichotomy k k' with less | rfl | more
      · rcases abreast log ne look is look' is' starter b b' less under under' with siblings | before
        · exact .inr (.inr (apart_of log (siblings_symm siblings) under under' hi hj use use' rfl rfl))
        · exact .inl (before i j e e' hi hj rfl rfl)
      · cases Option.some.inj (b.here.symm.trans b'.here)
        have eq := b.kind.symm.trans b'.kind
        cases eq
        exact absurd rfl ne
      · rcases abreast log (Ne.symm ne) look' is' look is starter.symm b' b more under' under with
          siblings | before
        · exact .inr (.inr (apart_of log siblings under under' hi hj use use' rfl rfl))
        · have := hb_lt (before j i e' e hj hi rfl rfl)
          omega
  · right
    left
    by_cases pre : c <+: e'.strand
    · refine ⟨c', ?_, context', fun iff => ?_⟩
      · rintro rfl
        exact one (equal (above'.above log context pre) (Nat.zero_le _))
      · exact one (equal (above'.above log context pre)
          (lengthLe (above.above log context' (iff.mpr (above'.pre log)))))
    · refine ⟨c, ?_, context, fun iff => pre (iff.mp (above.pre log))⟩
      rintro rfl
      exact pre ⟨_, List.nil_append _⟩

/-! ## The bindings an access reaches -/

section
variable {C : Type} [Code C P] {c : C} {env : Env} {n u : Machine P} {act : ActId} {name : String}
  {q : Nat} {o : StrandId} {acc : Access}

/-- An access made from origin `o` is at no binding but one of an activation
whose origin prefixes `o` or is a child of it, as a joined member's is. -/
def Near (e : Event) : Prop :=
  ∀ acc, e.kind = .access acc → ∃ q, Lineage.Local (e.origin ++ [q]) acc.place

theorem near_of_trace {src : StepSource} {ids : List StrandId}
    (step : stepAt c env u src = some n) (made : Trace Any (u.originOf src.concerns) ids u n)
    (kids : ∀ x ∈ ids, Child u (u.originOf src.concerns) x) : ∀ e ∈ stepEvents u n, Near e := by
  intro e he acc kind
  have reached := made.kind he fun _ _ _ h => by rw [kind] at h; cases h
  rcases StepEvents.source step he with ⟨_, origin, _⟩ | ⟨_, v, other⟩
  · rw [kind] at reached
    rw [origin]
    rcases reached with here | ⟨x, hx, below⟩
    · exact ⟨0, here.extend ⟨[0], rfl⟩⟩
    · obtain ⟨_, q, rfl⟩ := kids x hx
      exact ⟨q, below⟩
  · rw [kind] at other
    cases other

theorem mem_old_or_new (pre : u.trace.toList <+: n.trace.toList) (h : e ∈ n.trace.toList) :
    e ∈ u.trace.toList ∨ e ∈ stepEvents u n := by
  obtain ⟨es, eq⟩ := pre
  rw [StepCounts.stepEvents_append eq.symm]
  rw [← eq] at h
  exact List.mem_append.mp h

/-- The accesses of an execution that has not ended. -/
theorem near_open (steps : Preserves c env n)
    (reach : Reaches c env (Machine.start c) u) :
    Reaches c env u n → ∀ e ∈ u.trace.toList, Near e := by
  refine reaches_invariant (c := c) (env := env)
    (fun u : Machine P => Reaches c env u n → ∀ e ∈ u.trace.toList, Near e) ?_ ?_ reach
  · intro _ e he acc kind
    exact absurd kind (Machine.start_event_access he acc)
  · intro a b src before ih step rest e he
    have path : Reaches c env a n := .step _ _ _ _ step rest
    have pre := prefix_of_reaches before (.step _ _ _ _ step (.refl _))
    rcases mem_old_or_new pre he with old | new
    · exact ih path e old
    · obtain ⟨ids, made, _, kids, _⟩ := (steps a b src before step rest (steps.state ⟨before, path⟩)).locality
      exact near_of_trace step made kids e new

/-- The step that ends an execution names what its row names, and changes no
activation. -/
theorem trace_end {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (running : u.ended = none) (ended : n.ended ≠ none)
    (state : Lineage.State c env u u) (rows : RowsStayLocalIn c env n) :
    Trace Any (u.originOf src.concerns) [] u n ∧ n.store.acts = u.store.acts := by
  rcases endsOnlyByItsSource C P c env u n src step running ended with
    rfl | ⟨s, fs, ctl, rfl, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · simp only [stepAt] at step
    split at step
    · obtain ⟨status, trace, _⟩ :=
        StepCounts.terminated (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record step
      refine ⟨⟨_, trace, fun e he => ?_⟩, ?_⟩
      · cases List.mem_singleton.mp he
        exact .inl (by trivial)
      · unfold terminateStep at step
        split at step <;> try contradiction
        split at step <;> try contradiction
        cases step
        rfl
    · cases step
  · have id := Lineage.foundId look
    have ok := state.get look
    have act := (ok.stack.frame f (by rw [frames]; exact List.mem_cons_self)).origin
    have origin : st.origin = f.origin := by rw [Strand.origin, frames]
    have here : u.originOf s = f.origin := by simp [Machine.originOf, look, origin]
    have safe := ok.safe
    rw [origin] at safe
    have taken : StepTaken c env n u st.id := ⟨reach, n, by rw [id]; exact step, .refl _⟩
    have sources := rows.1 u st f fs store evs ctl taken (List.mem_of_find?_eq_some look) mode pending
      frames exec
    obtain ⟨stamp, windows, m₂, effs, control, eq⟩ :=
      ReplaySteps.rowNextOfWith (show stepBy c env u s = some n from step) look pending mode frames exec
    have quietRow := (rowQuiet (N := Any) stamp state.roots act safe exec sources).2
    rw [← Machine.afterStampedRow_eq] at quietRow
    have row := quietRow.trace
    show Trace Any (u.originOf s) [] u n ∧ n.store.acts = u.store.acts
    rw [here, eq]
    have kept (v : List Held) (y : StrandId) (ks : List EvKind) :
        (({ u.afterStampedRow st.id store evs stamp with ended := some v } : Machine P).emit y ks).store.acts =
          u.store.acts := by
      rw [Machine.emit_store]
      exact (quietRow.store state.roots).2
    have more (v : List Held) (y : StrandId) (ks : List EvKind)
        (quiet : ∀ k ∈ ks, Lineage.Kind Any f.origin [] k) : Trace Any f.origin [] u
          (({ u.afterStampedRow st.id store evs stamp with ended := some v } : Machine P).emit y ks) :=
      (row.trans (.same rfl)).trans (Quiet.emit _ y ks quiet).trace
    rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
    · have empty : st.id = [] := id.trans root
      simp only [applyControl, empty, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at control
      split at control
      · cases control
      · cases control
        obtain ⟨es, grown, fine⟩ := more (results.map Held.owned) [] [.ended]
          (fun k hk => by cases List.mem_singleton.mp hk; trivial)
        have same := kept (results.map Held.owned) [] [.ended]
        rw [empty] at grown same
        exact ⟨⟨es, grown, fine⟩, same⟩
    · simp only [applyControl] at control
      split at control
      · cases control
      · cases control
        obtain ⟨es, grown, fine⟩ := more [status] st.id
          [.hostCall fn args ((u.afterStampedRow st.id store evs stamp).counts f.origin).hostCalls, .ended]
          (fun k hk => by
            rcases List.mem_cons.mp hk with rfl | hk
            · trivial
            · cases List.mem_singleton.mp hk
              trivial)
        exact ⟨⟨es, grown, fine⟩, kept [status] st.id _⟩

/-- So its accesses are near its origin. -/
theorem near_end {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (running : u.ended = none) (ended : n.ended ≠ none)
    (state : Lineage.State c env u u) (rows : RowsStayLocalIn c env n) : ∀ e ∈ stepEvents u n, Near e :=
  near_of_trace step (trace_end reach step running ended state rows).1 (fun _ h => by cases h)

/-- Each access of an execution that meets the premises of
`ChapterTwelveRaceFree` is near its origin. -/
theorem near {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    (permitted : PermittedChoice J V env) (reach : Reaches c env (Machine.start c) n)
    (faithful : StepsFaithful c env J V den n) : ∀ e ∈ n.trace.toList, Near e := by
  have steps {u : Machine P} (faithful : StepsFaithful c env J V den u) (running : u.ended = none) :
      Preserves c env u := by
    apply preservesOfRows faithful.stayLocal running
    intro a b t turn mode pending run
    exact turn.row faithful.stayLocal faithful.sites permitted (Lineage.controls c env running) mode
      pending run
  cases ended : n.ended with
  | none => exact near_open (steps faithful ended) reach (.refl _)
  | some v =>
    have done : n.ended ≠ none := by rw [ended]; exact Option.some_ne_none v
    obtain ⟨u, src, before, last, running⟩ := Invariants.endedBy reach done
    have path : PassesThrough c env n u := ⟨before, .step _ _ _ _ last (.refl _)⟩
    have keeps := steps (MemberRestriction.faithful path faithful) running
    intro e he
    rcases mem_old_or_new (prefix_of_reaches before path.2) he with old | new
    · exact near_open keeps before (.refl _) e old
    · exact near_end before last running done (keeps.state ⟨before, .refl _⟩) faithful.stayLocal e new

/-! ## An activation a step begins -/

/-- A step begins activations of the origin it runs in, or of a child of it
that is no strand before the step. -/
theorem begun_origin {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (old : act ∉ u.store.acts) (new : act ∈ n.store.acts) :
    act.1 = u.originOf src.concerns ∨
      ∃ q, act.1 = u.originOf src.concerns ++ [q] ∧ ¬ Present u act.1 := by
  rcases ((StepActs.begins step).new act new).resolve_left old with ⟨eq, _⟩ | ⟨q, low, _, eq⟩
  · exact .inl eq
  · refine .inr ⟨q, by rw [eq], fun ⟨y, hy⟩ => ?_⟩
    have used := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).ids y (List.mem_of_find?_eq_some hy)
    rw [foundId hy, eq] at used
    have := used _ q (List.prefix_refl _)
    omega

/-- The members of a taken site are different children of one origin. -/
theorem taken_edges (reach : Reaches c env (Machine.start c) m) {k k' : MemberKey}
    (mem : (v, k) ∈ m.members) (mem' : (w, k') ∈ m.members) (taken : k.taken = true)
    (taken' : k'.taken = true) (origin : k.origin = k'.origin) (site : k.site = k'.site)
    (ne : k.index ≠ k'.index) : ∃ o i j, v = o ++ [i] ∧ w = o ++ [j] ∧ i ≠ j := by
  obtain ⟨b, _, ⟨eq, _, _, _, edge, _⟩, ⟨eq', _, _, _, edge', _⟩⟩ :=
    LaunchAccesses.sharedLaunch reach mem mem' taken taken' origin site
  rw [eq] at edge
  rw [eq'] at edge'
  exact ⟨_, _, _, edge, edge', by omega⟩

/-- No origin is below two children of one origin. -/
theorem one_edge {i j : Nat} (h : o ++ [i] <+: x) (h' : o ++ [j] <+: x) : i = j :=
  (sameEdge (equal (shorter h h' (by simp)) (by simp))).2

end

end StrandOrder

open StrandTrace StrandOrder Lineage in
/-- Of two uses, the earlier happens before the later, or a context separates
their strands, or two members of a taken site made them. -/
theorem strandsOrdered : StrandsOrdered := by
  intro C P _ c env m reach i j e e' lt hi hj use use'
  exact StrandOrder.ordered (StrandTrace.logged reach) lt hi hj use use'

open StrandTrace StrandOrder Lineage in
/-- What a strand used before or in the step that begins an activation happens
before each later use whose strand has the activation's contexts and whose
origin can start the activation. The later use need not access a binding of
it: a borrowed handle can depend on a binding that the use does not read. -/
theorem activationBefore {C P : Type} [Code C P] {c : C} {env : Env} {m m' n : Machine P}
    {src : StepSource} {act : ActId} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some m') (rest : Reaches c env m' n)
    (old : act ∉ m.store.acts) (new : act ∈ m'.store.acts) {i j : Nat} {e e' : Event}
    (lt : i < j) (early : i < m'.trace.size) (hi : n.trace[i]? = some e) (hj : n.trace[j]? = some e')
    (strand : e.strand = src.concerns) (use : e.kind.isUse = true) (use' : e'.kind.isUse = true)
    (isolated : ∀ z : StrandId, z ≠ [] → IsContext n z → (z <+: e'.strand ↔ z <+: act.1))
    (reachable : ∃ q : Nat, act.1 <+: e'.origin ++ [q]) : HappensBefore n.trace i j := by
  have reach' : Reaches c env (Machine.start c) m' := reach.tail step
  have reachN : Reaches c env (Machine.start c) n := Lineage.append reach' rest
  have live : src ≠ .terminate := by
    rintro rfl
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact old new
  obtain ⟨x, X, mv⟩ := moves reach step live
  have running : m.originOf src.concerns = x.origin := by simp [Machine.originOf, mv.before]
  have born := begun_origin reach step old new
  rw [running] at born
  have log := logged reachN
  have grown := growth reach (.step _ _ _ _ step rest)
  have ownN := grown.owner mv.owner
  -- A strand at or above the one that steps is above the activation.
  have above {z : StrandId} (pre : z <+: src.concerns) : z <+: act.1 := by
    have pre := chain pre ownN.under
    rcases born with eq | ⟨q, eq, _⟩
    · exact eq ▸ pre
    · rw [eq]
      exact chain pre ⟨[q], rfl⟩
  rcases ordered log lt hi hj use use' with before | ⟨z, ne, context, sep⟩ | ⟨k, k', ⟨z, pre, mem⟩,
    ⟨z', pre', mem''⟩, taken, taken', origin, site, diff⟩
  · exact before
  · rw [strand] at sep
    have iso := isolated z ne context
    by_cases inside : z <+: src.concerns
    · exact absurd ⟨fun _ => iso.mpr (above inside), fun _ => inside⟩ sep
    have reaches : z <+: e'.strand :=
      Classical.byContradiction fun out => sep ⟨fun h => absurd h inside, fun h => absurd h out⟩
    obtain ⟨y, hy, _⟩ := context
    have edge : ∃ q, z = x.origin ++ [q] ∧ act.1 = z ∧ ¬ Present m z := by
      rcases born with eq | ⟨q, eq, absent⟩
      · exact absurd (ownN.longest z ⟨y, hy⟩ (eq ▸ iso.mp reaches)) inside
      · rcases lastChild (eq ▸ iso.mp reaches) with sub | same
        · exact absurd (ownN.longest z ⟨y, hy⟩ sub) inside
        · exact ⟨q, same, eq.trans same.symm, by rw [same, ← eq]; exact absent⟩
    obtain ⟨q, _, same, absent⟩ := edge
    -- The step starts context `z`, after every use it makes.
    have reserved : FrameStep.Allocated m' act := (FrameStep.inv_reaches reach' (FrameStep.inv_start c)).acts act new
    obtain ⟨z₁, hz₁⟩ := (growth reach' rest).old z (same ▸ reserved.2) ⟨y, hy⟩
    have other : z ≠ src.concerns := fun eq => absent (eq ▸ ⟨x, mv.before⟩)
    rcases mv.each z z₁ other hz₁ with was | ⟨none, arrived⟩
    · exact absurd ⟨z₁, was⟩ absent
    obtain ⟨p, d, _, hp, starts, by', _, later, after⟩ :=
      mv.arrival (logged reach) other none (foundId hz₁) arrived
    have pre := prefix_of_reaches reach' rest
    have hp' : n.trace[p]? = some d := (getElem?_of_prefix pre (StrandTrace.inside hp)).trans hp
    have first : i < p := by
      rcases Nat.lt_trichotomy i p with less | rfl | more
      · exact less
      · cases Option.some.inj (hi.symm.trans hp')
        rw [starts] at use
        cases use
      · have quiet := (after i e more ((getElem?_of_prefix pre early).symm.trans hi)).1
        rw [quiet] at use
        cases use
    refine hb_trans (same_hb first hi hp' (strand.trans by'.symm))
      (down log ⟨y, hy⟩ hp' starts (fun l c hl hc => ?_) _ j e' (Nat.le_refl _) hj reaches)
    by_cases short : l < m'.trace.size
    · exact later l c ((getElem?_of_prefix pre short).symm.trans hl) hc
    · have := StrandTrace.inside hp
      omega
  · -- The members of a taken site reach no activation begun below another.
    obtain ⟨y, hy⟩ := Birth.listed reachN z k mem taken
    have home := log.homes i e hi (live_of use)
    have home' := log.homes j e' hj (live_of use')
    have inside : z <+: src.concerns := strand ▸ home.longest z ⟨y, hy⟩ pre
    obtain ⟨q, sub⟩ := reachable
    obtain ⟨o, l, l', ez, ez', far⟩ := taken_edges reachN mem mem'' taken taken' origin site diff
    rcases lastChild (chain (above inside) sub) with below | edge
    · exact absurd (one_edge (ez ▸ below) (ez' ▸ pre')) far
    -- The activation is the member's own, and its starter reads it at the join.
    have whole : z = act.1 := equal (above inside) (by rw [edge]; exact lengthLe sub)
    have self : z = src.concerns := by
      refine equal inside ?_
      rcases born with eq | ⟨r, eq, _⟩
      · rw [whole, eq]
        exact lengthLe mv.owner.under
      · have := lengthLe (chain inside mv.owner.under)
        rw [whole, eq, List.length_append, List.length_singleton] at this
        omega
    have shorter' : ¬ z <+: e'.origin := by
      intro h
      have := lengthLe h
      rw [edge, List.length_append, List.length_singleton] at this
      omega
    cases is : y.member with
    | false =>
      have ne : z ≠ [] := by rw [edge]; simp
      exact absurd (chain ((isolated z ne ⟨y, hy, is⟩).mpr (whole ▸ List.prefix_refl _)) home'.under) shorter'
    | true =>
      obtain ⟨o₁, r, ez₁, own₁⟩ := log.parent hy is
      obtain ⟨rfl, _⟩ := sameEdge (ez₁.symm.trans edge)
      obtain ⟨k₁, d, b⟩ := log.begun z y hy (log.apart hy is).2.1
      have starter : y.starter = e'.strand :=
        own₁.unique home' (b.starter is ▸ log.known k₁ d b.here) (log.known j e' hj)
      exact (nested log hy is .self hj hi use' starter.symm (strand.trans self.symm)).2 lt

open StrandTrace StrandOrder Lineage in
/-- What a strand used before or in the step that begins an activation happens
before each access to a binding of it. -/
theorem activationsOrdered : ActivationsOrdered := by
  intro C P Q _ c env J V den m m' n src act _ permitted values reach step rest faithful old new
    i j e e' a name lt early hi hj strand use kind root
  have reachN : Reaches c env (Machine.start c) n := Lineage.append (reach.tail step) rest
  have mem' : e' ∈ n.trace.toList := by
    rw [← Array.getElem?_toList] at hj
    exact List.mem_of_getElem? hj
  obtain ⟨q, reachable⟩ := near permitted reachN faithful e' mem' a kind
  exact activationBefore reach step rest old new lt early hi hj strand use (by rw [kind]; rfl)
    (fun z ne context => startedStrandIsolated C P c env n values reachN faithful.stayLocal z e' a
      act.1 act.2 name ne context mem' kind root)
    ⟨q, reachable act name root⟩

open StrandTrace StrandOrder in
/-- A step leaves no race on a binding or a named constant. -/
theorem bindingsOrdered : BindingsOrdered := by
  intro C P Q _ c env J V den m m' src separation permitted values reach step faithful _ _
    i j e a lt _ hi kind root clash
  have reach' : Reaches c env (Machine.start c) m' := reach.tail step
  obtain ⟨e', a', hj, kind', over, writes⟩ : ∃ e' a', m'.trace[j]? = some e' ∧ e'.kind = .access a' ∧
      a.place.overlaps a'.place = true ∧ (a.writes || a'.writes) = true := by
    unfold conflict at clash
    obtain ⟨s, _, o, h⟩ := e
    cases kind
    rw [hi] at clash
    cases hj : m'.trace[j]? with
    | none => simp [hj] at clash
    | some e' =>
      obtain ⟨s', k', o', h'⟩ := e'
      cases k' with
      | access a' =>
        simp only [hj, Bool.and_eq_true] at clash
        exact ⟨_, a', rfl, rfl, clash.1.2, clash.2⟩
      | _ => simp [hj] at clash
  have same : a'.place.root = a.place.root := by
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at over
    rcases over with h | h
    · exact h.1
    · exact h.1.symm
  have mem : e ∈ m'.trace.toList := by
    rw [← Array.getElem?_toList] at hi
    exact List.mem_of_getElem? hi
  have mem' : e' ∈ m'.trace.toList := by
    rw [← Array.getElem?_toList] at hj
    exact List.mem_of_getElem? hj
  cases place : a.place.root with
  | binding act name =>
    have use : e.kind.isUse = true := by rw [kind]; rfl
    have use' : e'.kind.isUse = true := by rw [kind']; rfl
    rcases ordered (logged reach') lt hi hj use use' with before | ⟨x, ne, context, sep⟩ | apart
    · exact before
    · have iso := startedStrandIsolated C P c env m' values reach' faithful.stayLocal x e a act.1 act.2 name
        ne context mem kind place
      have iso' := startedStrandIsolated C P c env m' values reach' faithful.stayLocal x e' a' act.1 act.2
        name ne context mem' kind' (same.trans place)
      exact absurd (iso.trans iso'.symm) sep
    · have program (l : Nat) (d : Event) (b : Access) (hl : m'.trace[l]? = some d) (hd : d.kind = .access b)
          (at' : b.place.root = .binding act name) : m'.objectReleaseAt l = false := by
        obtain ⟨s, _, o, h⟩ := d
        cases hd
        unfold Machine.objectReleaseAt
        rw [hl]
        split
        · next eq =>
          cases eq
          simp only at at'
          simp [Machine.cleanupObject?, at']
        · rfl
      have none := permissionSeparates C P Q c env J V den m' separation faithful.positions permitted reach'
        faithful.covered faithful.sites faithful.names i j e e' hi hj apart (program i e a hi kind place)
        (program j e' a' hj kind' (same.trans place))
        (fun b kb => by cases EvKind.access.inj (kind.symm.trans kb); rw [place]; rfl)
      rw [clash] at none
      cases none
  | constant x =>
    rcases Bool.or_eq_true_iff.mp writes with w | w
    · exact absurd place (reaches_spares_constants reach' mem kind w x)
    · exact absurd (same.trans place) (reaches_spares_constants reach' mem' kind' w x)
  | _ => rw [place] at root; exact root.elim

end Kernel
