import Whitefoot.ConcurrencyProof.StrandTrace
import Whitefoot.HappensBefore

/-!
# The orders between strands and on bindings (#1930)

Proves `StrandsOrdered`, `ActivationsOrdered` and `BindingsOrdered`.

Two strands are compared by climbing from starter to starter (`Under`), from
what the trace holds of each member (`StrandTrace.Log`). The climb from each
ends at a context. If the two contexts differ, one of them contains one strand
and not the other. If they are one, either a strand is above the other or two
members of one starter are, and the starter's trace orders the two members'
strands, unless they are siblings at a site whose permission was taken.
-/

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
    obtain ⟨o, j, rfl, own⟩ := log.owner _ _ look is
    exact chain (chain ih own.under) ⟨[j], rfl⟩

/-- A context that contains a strand contains each strand it is under. -/
theorem Under.above (log : Log m) (h : Under m c t) (context : IsContext m x) (pre : x <+: t) : x <+: c := by
  induction h with
  | self => exact pre
  | member look is _ ih =>
    obtain ⟨o, j, rfl, own⟩ := log.owner _ _ look is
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

/-- The start of a strand happens before every event of a strand under it. -/
theorem Under.down (log : Log m) (h : Under m w t) (b : Begin m w st k e) (hj : m.trace[j]? = some e')
    (eq : e'.strand = t) : HappensBefore m.trace k j := by
  induction h generalizing j e' with
  | self => exact start_hb (b.later j e' hj eq) b.here hj b.kind eq
  | member look is _ ih =>
    obtain ⟨k', d, b'⟩ := log.begun _ _ look (log.apart look is).2.1
    exact hb_trans (ih b'.here (b'.starter is)) (start_hb (b'.later j e' hj eq) b'.here hj b'.kind eq)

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
theorem after (is : st.member = true) (look : m.strand? w = some st) (bg : Begin m w st k b)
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
  have low := under.down log b hj eq
  rcases Nat.lt_trichotomy i k with less | rfl | more
  · have := hb_lt low
    exact ⟨fun _ => hb_trans (same_hb less hi b.here (own.trans (b.starter is).symm)) low, fun _ => by omega⟩
  · cases Option.some.inj (hi.symm.trans b.here)
    rw [b.kind] at use
    cases use
  · rcases after is look b more hi own with beside | ⟨done, l, d', hl, ds, dk, last, past⟩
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
  rcases after is look bg lt bg'.here own with beside | ⟨done, q, d, hq, ds, dk, last, past⟩
  · rcases beside.2 w' bg'.kind with eq | siblings
    · exact absurd eq.symm ne
    · exact .inl siblings
  · refine .inr fun i j e e' hi hj eq eq' => ?_
    exact hb_trans ((under.up log look done hq dk last).2 i e hi eq)
      (hb_trans (same_hb past hq bg'.here (ds.trans own.symm)) (under'.down log bg' hj eq'))

theorem apart_of (log : Log m) (siblings : Siblings m w v) (under : Under m w s) (under' : Under m v t)
    (hi : m.trace[i]? = some e) (hj : m.trace[j]? = some e') (eq : e.strand = s) (eq' : e'.strand = t) :
    Apart m e.origin e'.origin := by
  obtain ⟨k, k', hk, hk', taken, taken', origin, site, index⟩ := siblings
  exact ⟨k, k', ⟨w, chain (eq ▸ under.pre log) (log.homes i e hi), hk⟩,
    ⟨v, chain (eq' ▸ under'.pre log) (log.homes j e' hj), hk'⟩, taken, taken', origin, site, index⟩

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
        · exact .inr (.inr (apart_of log (siblings_symm siblings) under under' hi hj rfl rfl))
        · exact .inl (before i j e e' hi hj rfl rfl)
      · cases Option.some.inj (b.here.symm.trans b'.here)
        have eq := b.kind.symm.trans b'.kind
        cases eq
        exact absurd rfl ne
      · rcases abreast log (Ne.symm ne) look' is' look is starter.symm b' b more under' under with
          siblings | before
        · exact .inr (.inr (apart_of log siblings under under' hi hj rfl rfl))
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

end StrandOrder

theorem strandsOrdered_of (own : StrandTrace.EventsOwn) : StrandsOrdered := by
  intro C P _ c env m reach i j e e' lt hi hj use use'
  exact StrandOrder.ordered (StrandTrace.logged own reach) lt hi hj use use'

end Kernel
