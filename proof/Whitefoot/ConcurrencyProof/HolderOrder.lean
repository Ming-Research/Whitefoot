module

public import Whitefoot.ConcurrencyProof.HolderJoins
public import Whitefoot.ConcurrencyProof.HolderSources
public import Whitefoot.ConcurrencyProof.StateAccesses
public import Whitefoot.OwnProofs.ConstantsKept

/-! # The orders follow the holders of a handle (#1950)

Proves `HoldersKeepOrder`: the creation of a live object is settled for every
holder of its handles, and each leading use of a step that used the object is
seen at a holder or comes before the end of a handle.

Both halves follow one step (`taken_comes`, `taken_settled`, `taken_kept`).
What is seen at a holder whose handle the step takes comes before a leading
use of the step, or, where the step joins a strand, before all its uses. So it
is settled for each holder the step puts the handle at; and where the step
puts none, `HandlesMove` gives an end of a handle in the step, which comes
after.

A place under a frozen value is taken by the release of the value, after the
end of its object's life, on the strand that ended it. The creation half has
the creation of that object before the release from `HandlesInOrder`. The use
half has its use before the end of its life from its own holders, at a machine
with a shorter trace (`released_after`); that is why `uses_kept` goes by
induction on the size of the trace first, and then along the execution.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace HolderOrder

open HandleOrder HandlePlaces StepUses StepHistory
open StrandTrace (inside mem_events)
open StrandOrder (hb_trans same_hb)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m m' m₀ : Machine P} {src : StepSource} {i j k l N : Nat} {d e : Event} {a : Access} {p : Place}
  {o u : ObjId} {s : StrandId} {h : HandleHolder}

/-! ## What a step keeps -/

theorem access_next (t : Turn c env J V den m m' src) {by' : Access → Prop} (w : BeforeAccessOf c env m by' p i) :
    BeforeAccessOf c env m' by' p i := by
  obtain ⟨m₀, m₁, s, l, k, e, a, on, low, hl, kl, is, cov, lead, before⟩ := w
  exact ⟨m₀, m₁, s, l, k, e, a, StepOn.next on t.step, low, hl, kl, is, cov, lead, before.longer t.pre⟩

theorem activation_next (t : Turn c env J V den m m' src) {act : ActId} (w : BeforeActivation c env m act i) :
    BeforeActivation c env m' act i := by
  obtain ⟨m₀, m₁, s, k, e, on, absent, begun, hk, strand, use, before⟩ := w
  exact ⟨m₀, m₁, s, k, e, StepOn.next on t.step, absent, begun, hk, strand, use, before.longer t.pre⟩

theorem use_next (t : Turn c env J V den m m' src) (w : BeforeUseOf m s i) : BeforeUseOf m' s i := by
  obtain ⟨k, e, hk, strand, use, before⟩ := w
  exact ⟨k, e, at_longer t.pre hk, strand, use, before.longer t.pre⟩

theorem used_next (t : Turn c env J V den m m' src) (w : UsedUnended c env m u i) : UsedUnended c env m' u i := by
  obtain ⟨m₀, m₁, s, k, on, uses, lead, before, open'⟩ := w
  exact ⟨m₀, m₁, s, k, StepOn.next on t.step, uses, lead, before.longer t.pre, open'⟩

theorem settled_next (t : Turn c env J V den m m' src) (w : SettledFor c env m i h) : SettledFor c env m' i h := by
  cases h with
  | place p =>
    cases r : p.root with
    | binding act name =>
      simp only [SettledFor, r] at w ⊢
      exact w.imp (access_next t) (activation_next t)
    | state u =>
      simp only [SettledFor, r] at w ⊢
      exact access_next t w
    | constant name => simp only [SettledFor, r] at w
    | frozen u | word u =>
      simp only [SettledFor, r] at w ⊢
      obtain ⟨k, e, hk, made, before⟩ := w
      exact ⟨k, e, at_longer t.pre hk, made, before.longer t.pre⟩
  | result s => exact use_next t w
  | statement s => exact use_next t w
  | status => exact w.elim

theorem seen_next (t : Turn c env J V den m m' src) (w : Seen c env m o i h) : Seen c env m' o i h := by
  obtain ⟨w, frozen⟩ := w
  refine ⟨?_, fun p u eq r => used_next t (frozen p u eq r)⟩
  cases h with
  | place p =>
    cases r : p.root with
    | binding act name =>
      simp only [SeenAt, r] at w ⊢
      refine w.imp (access_next t) (Or.imp (activation_next t) fun w => ?_)
      obtain ⟨m₀, m₁, s, st, f, callers, target, header, seen, next, q, k, e, on, look, mode, owes, frames, here,
        root, held, selects, low, hk, use, before⟩ := w
      exact ⟨m₀, m₁, s, st, f, callers, target, header, seen, next, q, k, e, StepOn.next on t.step, look, mode,
        owes, frames, here, root, held, selects, low, hk, use, before.longer t.pre⟩
    | state u =>
      simp only [SeenAt, r] at w ⊢
      exact access_next t w
    | constant name => simp only [SeenAt, r] at w
    | frozen u | word u =>
      simp only [SeenAt, r] at w ⊢
      obtain ⟨m₀, m₁, s, k, on, uses, lead, before⟩ := w
      exact ⟨m₀, m₁, s, k, StepOn.next on t.step, uses, lead, before.longer t.pre⟩
  | result s => exact use_next t w
  | statement s => exact use_next t w
  | status => exact w.elim

/-! ## What a step puts -/

/-- A step writes or consumes under a frozen value right after it creates the
value's object, or to release what the object left after the end of its
life. -/
theorem frozen_access (t : Turn c env J V den m m' src) (low : m.trace.size ≤ l) (hl : m'.trace[l]? = some e)
    (kl : e.kind = .access a) (writes : a.writes = true) (root : a.place.root = .frozen u) :
    ∃ (q : Nat) (d : Event), q < l ∧ m'.trace[q]? = some d ∧ d.strand = src.concerns ∧
      ((m.trace.size ≤ q ∧ d.kind = .create u) ∨ (∃ b, d.kind = .endOfLife u b) ∧ a.kind = .consume) := by
  have uses : e.kind.usesObject u = true := by rw [kl]; exact access_uses (.inl root)
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := origin t.reach t.step low hl uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have from' := here.src
  rw [kl] at from' uses
  cases from' with
  | idle h =>
    rw [h u] at uses
    cases uses
  | row ran split _ =>
    have adm := ReplayMatch.rowAdmittedFrom x.reach _ ran.row (by simp [RowEvent.accesses]) a
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    simp only [Access.admitted, root, beq_iff_eq] at adm
    simp [Access.writes, adm] at writes
  | made kind' after =>
    obtain ⟨q, d, low', less, hq, dk⟩ := seen _ after
    obtain rfl := object_root (.inl root)
    exact ⟨q, d, less, hq, (own_use t.step low' hq (by rw [dk]; rfl)).1, .inl ⟨low', dk⟩⟩
  | word => cases writes
  | test _ _ _ tested split _ =>
    have reads := test_kind _ tested (fun _ h => by cases h) a
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    simp [Access.writes, reads] at writes
  | @release p walk rest owes =>
    obtain ⟨d, mem', strand, ends⟩ := lifeEnded t.reach x mem p walk (by rw [owes]; exact List.mem_cons_self) u
      (.inl root)
    obtain ⟨q, hq⟩ := List.getElem?_of_mem mem'
    rw [Array.getElem?_toList] at hq
    exact ⟨q, d, Nat.lt_of_lt_of_le (inside hq) low, at_longer t.pre hq, strand.trans id, .inr ⟨ends, rfl⟩⟩
  | @emptied o' b ob found after =>
    obtain ⟨q, d, low', less, hq, dk⟩ := seen _ after
    obtain rfl := object_root (.inl root)
    exact ⟨q, d, less, hq, (own_use t.step low' hq (by rw [dk]; rfl)).1, .inr ⟨⟨b, dk⟩, rfl⟩⟩

/-- What comes before a leading use of a step is settled for a place the step
wrote a handle to. -/
theorem written_settled (t : Turn c env J V den m m' src) (lead : LeadingUse m m' k)
    (w : AtOrBefore m'.trace i k) (low : m.trace.size ≤ l) (hl : m'.trace[l]? = some e)
    (kl : e.kind = .access a) (write : a.kind = .write) (cov : a.place.covers p = true)
    (plain : ∀ u, p.root ≠ .word u) : SettledFor c env m' i (.place p) := by
  have on : StepOn c env m' m m' src := ⟨t.reach, t.step, .refl _⟩
  have writes : a.writes = true := by simp [Access.writes, write]
  have root := covers_root cov
  have direct : BeforeAccessOf c env m' (·.writes = true) p i :=
    ⟨m, m', src, l, k, e, a, on, low, hl, kl, writes, cov, lead, w⟩
  cases r : p.root with
  | binding act name =>
    simp only [SettledFor, r]
    exact .inl direct
  | state u =>
    simp only [SettledFor, r]
    exact direct
  | constant name => exact absurd (root.symm.trans r) (reaches_spares_constants t.next (mem_trace hl) kl writes name)
  | word u => exact absurd r (plain u)
  | frozen u =>
    simp only [SettledFor, r]
    obtain ⟨q, d, _, hq, _, ⟨lowq, made⟩ | ⟨_, eq⟩⟩ := frozen_access t low hl kl writes (root.symm.trans r)
    · refine ⟨q, d, hq, made, ?_⟩
      obtain ⟨lowk, b, hk, use, _, first⟩ := lead
      rcases Nat.lt_trichotomy k q with lt | eq | lt
      · exact .inr (w.to (own_before t lowk hk use hq (by rw [made]; rfl) lt))
      · exact eq ▸ w
      · exact absurd made (first q d lowq lt hq u).1
    · rw [write] at eq
      cases eq

/-- What comes before a leading use of a step is settled for each holder the
step puts a handle at. -/
theorem put_settled (t : Turn c env J V den m m' src) (runs : m'.ended = none) (lead : LeadingUse m m' k)
    (w : AtOrBefore m'.trace i k) (held : m'.heldAt o h = true) (plain : Plain h) (puts : m.puts m' src o h = true) :
    SettledFor c env m' i h := by
  have own : BeforeUseOf m' src.concerns i := by
    obtain ⟨lowk, b, hk, use, _⟩ := lead
    exact ⟨k, b, hk, (own_use t.step lowk hk use).1, use, w⟩
  cases h with
  | place p =>
    simp only [Machine.puts, Bool.or_eq_true] at puts
    rcases puts with acc | root
    · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp acc
      cases kl : e.kind with
      | access a =>
        simp only [kl, Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨l, low, hl⟩ := step_index he
        exact written_settled t lead w low hl kl ok.1 ok.2 fun u => plain p u rfl
      | _ => simp [kl] at ok
    · cases r : p.root with
      | binding act name =>
        simp [r] at root
        obtain ⟨lowk, b, hk, use, _⟩ := lead
        simp only [SettledFor, r]
        exact .inr ⟨m, m', src, k, b, ⟨t.reach, t.step, .refl _⟩, root.1, root.2, hk,
          (own_use t.step lowk hk use).1, use, w⟩
      | _ => simp [r] at root
  | result s =>
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at puts
    rw [puts.1]
    exact own
  | statement s =>
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at puts
    rw [puts.1]
    exact own
  | status => simp [Machine.heldAt, runs] at held

/-! ## What a step takes -/

/-- The record of a strand that joins has not completed after the step. -/
theorem joined_active {n : Machine P} {x : Strand P} (step : stepAt c env m (.strand s) = some n)
    (look : m.strand? s = some x) (owes : x.pending = []) {ids : List StrandId} {cells : List Cell} {next : P}
    (mode : x.mode = .joining ids cells next) : ∃ X, n.strand? s = some X ∧ X.completed = false := by
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
  obtain ⟨hend, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
  have hs := ReplaySteps.joining_strands hend look active room owes mode raw
  have fields := FrameReach.goto_fields ({ x with steps := x.steps + 1, mode := .run } : Strand P) next
  rw [ReplaySteps.commitOf step raw]
  refine ⟨({ x with steps := x.steps + 1, mode := .run } : Strand P).goto next, ?_, fields.2.1.trans active⟩
  show Strands.strandAt b.strands s = _
  rw [hs]
  exact Strands.strandAt_setL_self look
    (StepWalk.goto_id ({ x with steps := x.steps + 1, mode := .run } : Strand P) next).symm

/-- Event `i` comes before a leading use of the step, or the step joins a
strand and `i` happens before each of its uses. -/
def Comes (m m' : Machine P) (i : Nat) : Prop :=
  (∃ k, LeadingUse m m' k ∧ AtOrBefore m'.trace i k) ∨
    i < m.trace.size ∧ (∃ s, ∃ e ∈ stepEvents m m', e.kind = .join s) ∧
      ∀ (j : Nat) (d : Event), m.trace.size ≤ j → m'.trace[j]? = some d → d.kind.isUse = true →
        HappensBefore m'.trace i j

/-- What is seen at a holder comes before a step that takes its handle, where
it comes before each release of a frozen value that holds the handle. -/
theorem taken_comes (t : Turn c env J V den m m' src) (old : i < m.trace.size)
    (plain : Plain h) (takes : m.takes m' src o h = true) (w : SeenAt c env m o i h)
    (released : ∀ p u, h = .place p → p.root = .frozen u → ∀ (l : Nat) (d : Event) (a : Access),
      m.trace.size ≤ l → m'.trace[l]? = some d → d.kind = .access a → a.writes = true →
      a.place.covers p = true → HappensBefore m'.trace i l) : Comes m m' i := by
  have lead {l : Nat} {d : Event} (low : m.trace.size ≤ l) (hl : m'.trace[l]? = some d) (use : d.kind.isUse = true)
      (other : ∀ o, d.kind ≠ .handleEnd o) (before : HappensBefore m'.trace i l) : Comes m m' i := by
    obtain ⟨k, first, order⟩ := lead_before t.reach t.step old low hl use other before
    exact .inl ⟨k, first, .inr order⟩
  cases h with
  | place p =>
    simp only [Machine.takes, Bool.or_eq_true] at takes
    rcases takes with acc | root
    · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp acc
      cases kl : e.kind with
      | access a =>
        simp only [kl, Bool.and_eq_true] at ok
        obtain ⟨l, low, hl⟩ := step_index he
        have over : p.overlaps a.place = true := by simp [Place.overlaps, ok.2]
        refine lead low hl (use_of_access kl) (fun _ eq => by rw [kl] at eq; cases eq) ?_
        cases r : p.root with
        | binding act name => exact seen_then statementUsesOrdered t (.inl ⟨_, _, r⟩) w low hl kl over ok.1
        | state u => exact seen_then statementUsesOrdered t (.inr ⟨_, r⟩) w low hl kl over ok.1
        | constant name => simp only [SeenAt, r] at w
        | frozen u => exact released p u rfl r l e a low hl kl ok.1 ok.2
        | word u => exact absurd r (plain p u rfl)
      | _ => simp [kl] at ok
    · cases r : p.root with
      | binding act name =>
        obtain ⟨s, n⟩ := act
        simp only [r, Bool.and_eq_true, beq_iff_eq] at root
        obtain ⟨e, he, kind⟩ := List.any_eq_true.mp root.2
        have join : ∃ e ∈ stepEvents m m', e.kind = .join s := ⟨e, he, beq_iff_eq.mp kind⟩
        exact .inr ⟨old, ⟨s, join⟩, fun j d low hj use => joined_seen t join r w low hj use⟩
      | _ => simp [r] at root
  | result s =>
    obtain ⟨e, he, kind⟩ := List.any_eq_true.mp (show (stepEvents m m').any (·.kind == .join s) = true from takes)
    have join : ∃ e ∈ stepEvents m m', e.kind = .join s := ⟨e, he, beq_iff_eq.mp kind⟩
    exact .inr ⟨old, ⟨s, join⟩, fun j d low hj use => joined_use t join w low hj use⟩
  | statement s =>
    simp only [Machine.takes, Bool.and_eq_true, beq_iff_eq] at takes
    obtain ⟨eq, any⟩ := takes
    obtain ⟨e, he, kind⟩ := List.any_eq_true.mp any
    have kind := beq_iff_eq.mp kind
    obtain ⟨l, low, hl⟩ := step_index he
    have use : e.kind.isUse = true := by rw [kind]; rfl
    obtain ⟨k, b, hk, strand, _, before⟩ := w
    refine lead low hl use (fun _ eq => by rw [kind] at eq; cases eq) ((before.longer t.pre).to ?_)
    exact same_hb (Nat.lt_of_lt_of_le (inside hk) low) (at_longer t.pre hk) hl
      (strand.trans (eq.trans (own_use t.step low hl use).1.symm))
  | status => cases takes

/-- What comes before a step is settled for each holder the step puts a
handle at. -/
theorem taken_settled (t : Turn c env J V den m m' src) (runs : m'.ended = none) (w : Comes m m' i)
    (held : m'.heldAt o h = true) (plain : Plain h) (puts : m.puts m' src o h = true) :
    SettledFor c env m' i h := by
  rcases w with ⟨k, lead, w⟩ | ⟨old, ⟨s, join⟩, all⟩
  · exact put_settled t runs lead w held plain puts
  suffices ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ m'.trace[l]? = some d ∧ d.kind.isUse = true ∧
      ∀ o, d.kind ≠ .handleEnd o by
    obtain ⟨l, d, low, hl, use, other⟩ := this
    obtain ⟨k, lead, order⟩ := lead_before t.reach t.step old low hl use other (all l d low hl use)
    exact put_settled t runs lead (.inr order) held plain puts
  cases h with
  | place p =>
    have puts' := puts
    simp only [Machine.puts, Bool.or_eq_true] at puts'
    rcases puts' with acc | root
    · obtain ⟨e, he, ok⟩ := List.any_eq_true.mp acc
      obtain ⟨l, low, hl⟩ := step_index he
      cases kl : e.kind with
      | access a => exact ⟨l, e, low, hl, by rw [kl]; rfl, fun _ eq => by rw [kl] at eq; cases eq⟩
      | _ => simp [kl] at ok
    · cases r : p.root with
      | binding act name =>
        simp [r] at root
        obtain ⟨_, _, _, _, moved, _⟩ := HandleSteps.join_turn t.reach t.step join
        rcases (moved.acts act).mp root.2 with h | h | ⟨h, _⟩
        · cases h
        · cases h
        · exact absurd h root.1
      | _ => simp [r] at root
  | result s' =>
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at puts
    obtain ⟨_, y, v, found, result, _⟩ := HandleSteps.result_iff.mp held
    obtain ⟨e, he, kind⟩ := join
    obtain ⟨r, x, ids, cells, next, rfl, look, owes, mode, _⟩ := HandleSteps.join_source t.reach t.step he kind
    obtain ⟨X, there, active⟩ := joined_active t.step look owes mode
    rw [puts.1] at found
    obtain rfl : X = y := Option.some.inj (there.symm.trans found)
    rw [(HandleSteps.neat t.next).result X (List.mem_of_find?_eq_some there) active] at result
    cases result
  | statement s' =>
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at puts
    obtain ⟨e, he, kind⟩ := List.any_eq_true.mp puts.2
    have kind := beq_iff_eq.mp kind
    obtain ⟨l, low, hl⟩ := step_index he
    exact ⟨l, e, low, hl, by rw [kind]; rfl, fun _ eq => by rw [kind] at eq; cases eq⟩
  | status => simp [Machine.heldAt, runs] at held

/-- A use is seen at a holder of the object's handles, or comes before the end
of one. -/
def Kept (c : C) (env : Env) (m : Machine P) (o : ObjId) (i : Nat) : Prop :=
  (∃ h, m.heldAt o h = true ∧ Plain h ∧ Seen c env m o i h) ∨
    ∃ (k : Nat) (e : Event), m.trace[k]? = some e ∧ e.kind = .handleEnd o ∧ AtOrBefore m.trace i k

/-- What comes before a step that takes a handle is seen at the holder the step
puts it at, or comes before the end of a handle that the step makes. -/
theorem taken_kept (t : Turn c env J V den m m' src) (runs : m'.ended = none) (was : m.liveAt o = true)
    (live : m'.liveAt o = true) (held : m.heldAt o h = true) (plain : Plain h)
    (takes : m.takes m' src o h = true) (first : (Machine.start c : Machine P).trace.size ≤ i)
    (w : Comes m m' i) : Kept c env m' o i := by
  by_cases put : ∃ h', m'.heldAt o h' = true ∧ Plain h' ∧ m.puts m' src o h' = true
  · obtain ⟨h', held', plain', puts⟩ := put
    exact .inl ⟨h', held', plain', seen_of_settled t.next first (taken_settled t runs w held' plain' puts)⟩
  · have kept (h' : HandleHolder) (after : m'.heldAt o h' = true) : m.heldAt o h' = true := by
      rcases HandleSteps.holders_gain t.reach t.step h' after with was | puts
      · exact was
      refine Classical.byContradiction fun no => put ⟨h', after, fun p u eq r => no ?_, puts⟩
      subst eq
      exact decide_eq_true (word_next t.reach t.step t.faithful.stayLocal r (of_decide_eq_true after))
    obtain ⟨d, hd, ends⟩ := HandleSteps.take_fewer t.reach t.step (t.before.counted m ⟨t.reach, .refl _⟩)
      (t.faithful.counted m' ⟨t.next, .refl _⟩) was live h held takes kept
      fun a => Bool.eq_false_iff.mpr fun b => put ⟨h, a, plain, b⟩
    obtain ⟨q, low, hq⟩ := step_index hd
    refine .inr ?_
    rcases w with ⟨k, lead, w⟩ | ⟨_, _, all⟩
    · have lt := ending_last t.reach t.step lead low hq ends
      obtain ⟨lowk, b, hk, use, _⟩ := lead
      exact ⟨q, d, hq, ends, .inr (w.to (own_before t lowk hk use hq (by rw [ends]; rfl) lt))⟩
    · exact ⟨q, d, hq, ends, .inr (all q d low hq (by rw [ends]; rfl))⟩

/-! ## The premises along an execution -/

/-- The premises of `HoldersKeepOrder` on a reached machine. -/
structure Good (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q) (m : Machine P) : Prop where
  sound : SeparationSound J V den
  permitted : PermittedChoice J V env
  values : StartArgsAreValues c
  reach : Reaches c env (Machine.start c) m
  faithful : StepsFaithful c env J V den m
  free : ¬ Race m.trace
  order : HandlesInOrder m

theorem Good.back (g : Good c env J V den m) (start : Reaches c env (Machine.start c) m₀)
    (path : Reaches c env m₀ m) : Good c env J V den m₀ where
  sound := g.sound
  permitted := g.permitted
  values := g.values
  reach := start
  faithful := MemberRestriction.faithful ⟨start, path⟩ g.faithful
  free := fun race => g.free (race_of_prefix race (prefix_of_reaches start path))
  order := handlesInOrder_of_reaches start path g.order

theorem Good.turn (g : Good c env J V den m') (start : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some m') : Turn c env J V den m m' src :=
  have before := g.back start (.step _ _ _ _ step (.refl _))
  { sound := g.sound, permitted := g.permitted, values := g.values, reach := start, step := step,
    faithful := g.faithful, free := before.free, order := before.order }

theorem size_le (start : Reaches c env (Machine.start c) m₀) (path : Reaches c env m₀ m) :
    m₀.trace.size ≤ m.trace.size := by
  simpa using (prefix_of_reaches start path).length_le

/-! ## The creation -/

/-- An object that a step made has no holder in a word: the place its creation
wrote is no word's, and no later step puts a handle in one. -/
theorem made_plain (g : Good c env J V den m) (runs : m.ended = none)
    (first : (Machine.start c : Machine P).trace.size ≤ i) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (held : m.heldAt o h = true) : Plain h := by
  intro p u eq r
  subst eq
  obtain ⟨m₀, m₁, s, on, low, there⟩ := locate g.reach i e first hi
  have start := on.before.tail on.step
  have t := (g.back start on.after).turn on.before on.step
  have open' : m₁.ended = none := by
    cases on.after with
    | refl => exact runs
    | step _ b _ _ next rest => exact ((g.back (start.tail next) rest).turn start next).running
  have here := word_back start on.after g.faithful.stayLocal r (of_decide_eq_true held)
  obtain ⟨_, _, _, same, ⟨hs, adm⟩, _⟩ := sole_holder (h := .place p) on.before on.step
    (t.faithful.counted m₁ ⟨start, .refl _⟩) open' low there made (decide_eq_true here)
  cases same
  exact (ChildEvents.admitted_write_not_object rfl rfl adm).2 r

/-- The creation of an object is settled for the holder the creating step
leaves. -/
theorem created_settled (t : Turn c env J V den m m' src) (runs : m'.ended = none) (low : m.trace.size ≤ j)
    (hj : m'.trace[j]? = some e) (made : e.kind = .create o) (held : m'.heldAt o h = true)
    (lead : LeadingUse m m' k) (w : AtOrBefore m'.trace i k) : SettledFor c env m' i h := by
  obtain ⟨p, l, d, rfl, ⟨hs, adm⟩, lowl, hl, kl⟩ := sole_holder t.reach t.step
    (t.faithful.counted m' ⟨t.next, .refl _⟩) runs low hj made held
  exact written_settled t lead w lowl hl kl rfl (by simp [Place.covers, List.isPrefixOf_iff_prefix])
    fun _ => (ChildEvents.admitted_write_not_object rfl rfl adm).2

/-- The creation of a live object that a step made is settled for every holder
of its handles. -/
theorem creations_settled (g : Good c env J V den m) (runs : m.ended = none)
    (live : m.liveAt o = true) (first : (Machine.start c : Machine P).trace.size ≤ i) (hi : m.trace[i]? = some e)
    (made : e.kind = .create o) (held : m.heldAt o h = true) : SettledFor c env m i h := by
  have key : Good c env J V den m → m.ended = none → ∀ o, m.liveAt o = true → ∀ (i : Nat) (e : Event),
      (Machine.start c : Machine P).trace.size ≤ i → m.trace[i]? = some e → e.kind = .create o →
      ∀ h, m.heldAt o h = true → SettledFor c env m i h := by
    refine reaches_invariant (fun x : Machine P => Good c env J V den x → x.ended = none → ∀ o,
      x.liveAt o = true → ∀ (i : Nat) (e : Event), (Machine.start c : Machine P).trace.size ≤ i →
      x.trace[i]? = some e → e.kind = .create o → ∀ h, x.heldAt o h = true → SettledFor c env x i h) ?_ ?_ g.reach
    · intro _ _ o _ i e first hi
      exact absurd (inside hi) (Nat.not_lt.mpr first)
    · intro x y src before ih step g runs o live i e first hi made h held
      have t := g.turn before step
      by_cases old : i < x.trace.size
      · have hi' := (getElem?_of_prefix t.pre old).symm.trans hi
        have there := create_old before hi' made
        have past := ih (g.back before (.step _ _ _ _ step (.refl _))) t.running o
          (live_before before step live there) i e first hi' made
        by_cases kept : x.heldAt o h = true
        · exact settled_next t (past h kept)
        have puts := (HandleSteps.holders_gain before step h held).resolve_left kept
        have plain := made_plain g runs first hi made held
        by_cases some' : ∃ h', x.heldAt o h' = true ∧ x.takes y src o h' = true
        · obtain ⟨h', held', takes⟩ := some'
          have w := past h' held'
          refine taken_settled t runs (taken_comes t old
            (made_plain (g.back before (.step _ _ _ _ step (.refl _))) t.running first hi' made held') takes
            (seen_of_settled (o := o) before first w).1 ?_) held plain puts
          intro p u eq r l d a low hl kl _ cov
          subst eq
          simp only [SettledFor, r] at w
          obtain ⟨k, e', hk, made', order⟩ := w
          exact (order.longer t.pre).to ((g.order u k l e' d (Nat.lt_of_lt_of_le (inside hk) low)
            (at_longer t.pre hk) hl).1 made'
              (by rw [kl]; exact access_uses (.inl ((covers_root cov).symm.trans r))))
        · obtain ⟨d, hd, kind⟩ := HandleSteps.put_makes before step (t.before.counted x ⟨before, .refl _⟩)
            (t.faithful.counted y ⟨t.next, .refl _⟩) live h held puts
            fun h' a => Bool.eq_false_iff.mpr fun b => some' ⟨h', a, b⟩
          obtain ⟨l, low, hl⟩ := step_index hd
          rcases kind with kd | kd
          · exact absurd (create_new before step low hl kd).1 there
          · have using' : d.kind.usesObject o = true := by
              rcases kd with k | k <;> (rw [k]; simp [EvKind.usesObject, EvKind.objectUse])
            have order := (g.order o i l e d (Nat.lt_of_lt_of_le old low) hi hl).1 made using'
            obtain ⟨k, lead, w⟩ := lead_before before step old low hl (use_of_object using')
              (fun _ eq => by rcases kd with k | k <;> (rw [k] at eq; cases eq)) order
            exact put_settled t runs lead (.inr w) held plain puts
      · have low := Nat.le_of_not_lt old
        exact created_settled t runs low hi made held (leading_create before step low hi made) (.inl rfl)
  exact key g runs o live i e first hi made h held

/-! ## The uses -/

/-- Each leading use of a step that used a live object is kept. -/
def UsesKept (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ o, m.liveAt o = true → ∀ (m₀ m₁ : Machine P) (s : StepSource) (i : Nat), StepOn c env m m₀ m₁ s →
    (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) → LeadingUse m₀ m₁ i → Kept c env m o i

/-- An event made after the machine `m₀` was made by a step after it. -/
theorem locate_from (start : Reaches c env (Machine.start c) m₀) (path : Reaches c env m₀ m) :
    m₀.trace.size ≤ i → m.trace[i]? = some e → ∃ b₀ b₁ s, Reaches c env m₀ b₀ ∧
      stepAt c env b₀ s = some b₁ ∧ Reaches c env b₁ m ∧ b₀.trace.size ≤ i ∧ b₁.trace[i]? = some e := by
  refine reaches_invariant (fun x : Machine P => m₀.trace.size ≤ i → x.trace[i]? = some e →
    ∃ b₀ b₁ s, Reaches c env m₀ b₀ ∧ stepAt c env b₀ s = some b₁ ∧ Reaches c env b₁ x ∧
      b₀.trace.size ≤ i ∧ b₁.trace[i]? = some e) ?_ ?_ path
  · intro low hi
    exact absurd (inside hi) (Nat.not_lt.mpr low)
  · intro x y src before ih step low hi
    by_cases old : i < x.trace.size
    · have pre := prefix_of_reaches (Lineage.append start before) (.step _ _ _ _ step (.refl _))
      obtain ⟨b₀, b₁, s, path, step', after, rest⟩ := ih low ((getElem?_of_prefix pre old).symm.trans hi)
      exact ⟨b₀, b₁, s, path, step', after.tail step, rest⟩
    · exact ⟨x, y, src, before, step, .refl _, Nat.le_of_not_lt old, hi⟩

/-- A holder is left, or the use comes before the end of a handle. The end of
the object's life needs no record of who saw the use at that holder. -/
def Lasting (m : Machine P) (o : ObjId) (i : Nat) : Prop :=
  (∃ h, m.heldAt o h = true) ∨
    ∃ (k : Nat) (e : Event), m.trace[k]? = some e ∧ e.kind = .handleEnd o ∧ AtOrBefore m.trace i k

theorem Kept.lasting (kept : Kept c env m o i) : Lasting m o i :=
  kept.imp (fun ⟨h, held, _⟩ => ⟨h, held⟩) id

/-- Each leading use of a step that used a live object lasts. -/
def UsesLast (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ o, m.liveAt o = true → ∀ (m₀ m₁ : Machine P) (s : StepSource) (i : Nat), StepOn c env m m₀ m₁ s →
    (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) → LeadingUse m₀ m₁ i → Lasting m o i

/-- The uses last at every shorter trace. A use can end a borrowed container,
so the argument on one trace asks this of the traces before that end. -/
def Shorter (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q) (N : Nat) : Prop :=
  ∀ b : Machine P, Good c env J V den b → b.trace.size < N → b.ended = none → UsesLast c env b

theorem Shorter.mono {N N' : Nat} (le : N ≤ N') (last : Shorter (P := P) c env J V den N') :
    Shorter (P := P) c env J V den N :=
  fun b g short => last b g (Nat.lt_of_lt_of_le short le)

theorem UsesKept.last (kept : UsesKept c env m) : UsesLast c env m :=
  fun o live m₀ m₁ s i on uses lead => (kept o live m₀ m₁ s i on uses lead).lasting

/-- What is seen at a frozen value by a use of its object happens before the
release of the value. -/
theorem released_after (g : Good c env J V den m') (t : Turn c env J V den m m' src)
    (shorter : ∀ b : Machine P, Good c env J V den b → b.trace.size < m'.trace.size → b.ended = none →
      UsesLast c env b)
    (w : UsedUnended c env m u i) (low : m.trace.size ≤ l) (hl : m'.trace[l]? = some e)
    (kl : e.kind = .access a) (writes : a.writes = true) (root : a.place.root = .frozen u) :
    HappensBefore m'.trace i l := by
  obtain ⟨a₀, a₁, s, k, on, ⟨v, mem, using'⟩, lead, before, unended⟩ := w
  have T := t.earlier on
  have start := on.before.tail on.step
  have on' := StepOn.next on t.step
  have there : m.obj? u ≠ none := by
    obtain ⟨j, lowj, hj⟩ := step_index mem
    exact stays start on.after (there_after T lowj hj using')
  obtain ⟨q, d, less, hq, strand, ⟨lowq, made⟩ | ⟨⟨b, ends⟩, _⟩⟩ := frozen_access t low hl kl writes root
  · exact absurd (create_new t.reach t.step lowq hq made).1 there
  have useq : d.kind.isUse = true := by rw [ends]; rfl
  have own := (own_use t.step low hl (use_of_access kl)).1
  refine (before.longer t.pre).to ?_
  by_cases early : q < a₁.trace.size
  · have lowq := Nat.le_of_not_lt fun lt => unended q d b (at_earlier on' hq lt) ends
    have there := own_use on.step lowq (at_made on' hq early) useq
    obtain ⟨lowk, f, hk, usek, _⟩ := lead
    have hk' := at_longer (StepOn.pre on) hk
    exact same_hb (Nat.lt_of_lt_of_le (inside hk') low) (at_longer t.pre hk') hl
      ((own_use on.step lowk hk usek).1.trans (there.1.symm.trans (strand.trans own.symm)))
  · obtain ⟨b₀, b₁, s', path, step, rest, lowq, hq'⟩ := locate_from start on'.after (Nat.le_of_not_lt early) hq
    have begin' := Lineage.append start path
    have T' : Turn c env J V den b₀ b₁ s' := (g.back (begin'.tail step) rest).turn begin' step
    have order : HappensBefore b₁.trace k q := by
      refine life_of_holder_or_end T' (fun live => ?_) lowq hq' ends
      exact shorter b₀ (g.back begin' (.step _ _ _ _ step rest)) (Nat.lt_of_le_of_lt lowq (inside hq)) T'.running
        u live a₀ a₁ s k ⟨on.before, on.step, path⟩ ⟨v, mem, using'⟩ lead
    exact hb_trans (before_longer (prefix_of_reaches (begin'.tail step) rest) order)
      (same_hb less hq hl (strand.trans own.symm))

/-- Each leading use of a step that uses an object is kept after the step. -/
theorem first_kept (t : Turn c env J V den m m' src) (runs : m'.ended = none) (live : m'.liveAt o = true)
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some e) (using' : e.kind.usesObject o = true)
    (lead : LeadingUse m m' i) : Kept c env m' o i := by
  rcases source t low hj using' with ⟨q, d, lowq, hq, made⟩ | ⟨there, holder⟩
  · obtain ⟨_, _, p, _, _, _, here⟩ := create_born t.reach t.step lowq hq made
    have held : m'.heldAt o (.place p) = true := decide_eq_true here
    obtain ⟨_, _, _, same, ⟨hs, adm⟩, _⟩ := sole_holder t.reach t.step
      (t.faithful.counted m' ⟨t.next, .refl _⟩) runs lowq hq made held
    cases same
    exact .inl ⟨_, held, plain_place fun _ => (ChildEvents.admitted_write_not_object rfl rfl adm).2,
      seen_of_settled t.next (Nat.le_trans (start_size t.reach) lead.1)
        (created_settled t runs lowq hq made held lead (.inl rfl))⟩
  · rcases holder live with ⟨h, held, plain, w⟩ | ⟨q, d, lowq, hq, ends⟩
    · rcases HandleSteps.holders_lose t.reach t.step h held with still | takes
      · exact .inl ⟨h, still, plain, w i lead⟩
      · exact taken_kept t runs (live_before t.reach t.step live there) live held plain takes
          (Nat.le_trans (start_size t.reach) lead.1) (.inl ⟨i, lead, .inl rfl⟩)
    · have lt := ending_last t.reach t.step lead lowq hq ends
      obtain ⟨lowi, b, hi, use, _⟩ := lead
      exact .inr ⟨q, d, hq, ends, .inr (own_before t lowi hi use hq (by rw [ends]; rfl) lt)⟩

/-- Once an actual take has supplied the ordinary holder witness, the
continuation no longer needs the path of the original borrow. -/
theorem kept_next (g : Good c env J V den m') (t : Turn c env J V den m m' src)
    (shorter : ∀ b : Machine P, Good c env J V den b → b.trace.size < m'.trace.size → b.ended = none →
      UsesLast c env b)
    (runs : m'.ended = none) (was : m.liveAt o = true) (live : m'.liveAt o = true)
    (first : (Machine.start c : Machine P).trace.size ≤ i) (old : i < m.trace.size)
    (kept : Kept c env m o i) : Kept c env m' o i := by
  rcases kept with ⟨h, held, plain, w⟩ | ⟨k, e, hk, kind, before⟩
  · rcases HandleSteps.holders_lose t.reach t.step h held with still | takes
    · exact .inl ⟨h, still, plain, seen_next t w⟩
    · refine taken_kept t runs was live held plain takes first (taken_comes t old plain takes w.1 ?_)
      intro p v eq r l d a low hl kl writes cov
      exact released_after g t shorter (w.2 p v eq r) low hl kl writes ((covers_root cov).symm.trans r)
  · exact .inr ⟨k, e, at_longer t.pre hk, kind, before.longer t.pre⟩

/-- Follow a use that is kept at the end of its step along the rest of the
execution. What made it so, a read or a take, no longer matters. -/
theorem kept_after (g : Good c env J V den m) (last : Shorter (P := P) c env J V den m.trace.size)
    {m₁ : Machine P} (on : StepOn c env m m₀ m₁ src) (there : m₁.obj? o ≠ none) (lead : LeadingUse m₀ m₁ i)
    (now : m₁.ended = none → m₁.liveAt o = true → Kept c env m₁ o i) (runs : m.ended = none)
    (live : m.liveAt o = true) : Kept c env m o i := by
  have start := on.before.tail on.step
  refine reaches_invariant (fun x : Machine P => Reaches c env x m → x.ended = none → x.liveAt o = true →
    Kept c env x o i) ?_ ?_ on.after (.refl _) runs live
  · exact fun _ => now
  · intro x y src path ih' step rest runs live
    have begin' := Lineage.append start path
    have gy := g.back (begin'.tail step) rest
    have t := gy.turn begin' step
    have was := live_before begin' step live (stays start path there)
    have most := size_le (begin'.tail step) rest
    refine kept_next gy t (last.mono most) runs was live
      (Nat.le_trans (start_size on.before) lead.1) ?_ (ih' (.step _ _ _ _ step rest) t.running was)
    obtain ⟨_, _, hi, _⟩ := lead
    exact Nat.lt_of_lt_of_le (inside hi) (size_le start path)

theorem uses_kept : ∀ (N : Nat) (m : Machine P), Good c env J V den m →
    m.trace.size < N → m.ended = none → UsesKept c env m := by
  intro N
  induction N with
  | zero => exact fun _ _ less => absurd less (Nat.not_lt_zero _)
  | succ N ih =>
    intro m g less runs o live m₀ m₁ s i on ⟨u, mem, using'⟩ lead
    have start := on.before.tail on.step
    have T := (g.back start on.after).turn on.before on.step
    obtain ⟨j, lowj, hj⟩ := step_index mem
    have there := there_after T lowj hj using'
    exact kept_after g (fun b gb short ended => (ih b gb (by omega) ended).last) on there lead
      (fun runs live => first_kept T runs live lowj hj using' lead) runs live

/-- Both halves at a machine that meets the premises, the first for each
creation a step made. -/
theorem holders_keep (g : Good c env J V den m) (runs : m.ended = none)
    (live : m.liveAt o = true) :
    (∀ (i : Nat) (e : Event), (Machine.start c : Machine P).trace.size ≤ i → m.trace[i]? = some e →
      e.kind = .create o → ∀ h, m.heldAt o h = true → SettledFor c env m i h) ∧
    ∀ (m₀ m₁ : Machine P) (src : StepSource) (i : Nat), StepOn c env m m₀ m₁ src →
      (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) → LeadingUse m₀ m₁ i →
      (∃ h, m.heldAt o h = true ∧ SeenAt c env m o i h) ∨
        ∃ (k : Nat) (e : Event), m.trace[k]? = some e ∧ e.kind = .handleEnd o ∧ AtOrBefore m.trace i k :=
  ⟨fun _ _ first hi made _ held => creations_settled g runs live first hi made held,
    fun m₀ m₁ s i on used lead => (uses_kept _ m g (Nat.lt_succ_self _) runs o live m₀ m₁ s i on used lead).imp
      (fun ⟨h, held, _, w⟩ => ⟨h, held, w.1⟩) fun h => h⟩

end HolderOrder

/-- The creation of a live object comes before whoever holds a handle of it,
and each use of the object before whoever takes the handle last. -/
theorem holdersKeepOrder : HoldersKeepOrder := by
  intro C P Q _ c env J V den m sound permitted values reach faithful free order runs o live
  obtain ⟨settled, kept⟩ :=
    HolderOrder.holders_keep ⟨sound, permitted, values, reach, faithful, free, order⟩ runs live
  exact ⟨settled, kept⟩

namespace HolderOrder

theorem handlesOrdered : HandlesOrdered :=
  handlesOrdered_of statementUsesOrdered handlesMove holdersKeepOrder

theorem frozenWordsOrdered : FrozenWordsOrdered :=
  frozenWordsOrdered_of handlesOrdered

theorem chapterTwelveRaceFree : ChapterTwelveRaceFree :=
  chapterTwelveRaceFree_of bindingsOrdered statesOrdered handlesOrdered frozenWordsOrdered

#print axioms handlesOrdered
#print axioms frozenWordsOrdered
#print axioms chapterTwelveRaceFree

end HolderOrder

end Kernel
