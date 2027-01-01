module

public import Whitefoot.CallProof.Beginnings
public import Whitefoot.ConcurrencyProof.HolderOrder

/-! # The first take of a borrowed handle [EXEC-4]

A leading use can depend on a holder that the turn never reads. Follow
that particular place until a take. Only then can the ordinary transfer
proof use a newly placed handle or an ordered handle end.
-/

@[expose] public section


namespace Kernel.HolderOrder

open HandleOrder HandlePlaces

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {ms : Nat → Machine P} {a n i : Nat}
  {o : ObjId} {p : Place}

/-- Each actual edge needs order and race freedom only at its source. -/
def Turns (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (ms : Nat → Machine P) (n : Nat) : Prop :=
  ∀ j < n, ∀ s, stepAt c env (ms j) s = some (ms (j+1)) → Turn c env J V den (ms j) (ms (j+1)) s

theorem Good.turns (good : Good c env J V den (ms n)) (run : RunTo c env ms n) :
    Turns c env J V den ms n :=
  fun _ lt _ step => (good.back (run.started lt) (run.reaches lt (Nat.le_refl _))).turn
    (run.started (Nat.le_of_lt lt)) step

/-- Discharge the edge premises from the final turn, even if its result
is the first machine with a race. -/
theorem Turns.of_last {s : StepSource} (run : RunTo c env ms (n+1))
    (last : Turn c env J V den (ms n) (ms (n+1)) s) : Turns c env J V den ms (n+1) := by
  have g : Good c env J V den (ms n) :=
    ⟨last.sound, last.permitted, last.values, last.reach, last.before, last.free, last.order⟩
  intro j lt src step
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | earlier
  · subst j
    exact ⟨last.sound, last.permitted, last.values, last.reach, step, last.faithful, last.free, last.order⟩
  · exact g.turns (run.before (Nat.le_succ n)) j earlier src step

/-- For a place, takes depends only on the two machines. Quantify over
sources so a later application can use the actual source of the step. -/
def Untaken (ms : Nat → Machine P) (a n : Nat) (o : ObjId) (p : Place) : Prop :=
  ∀ j, a ≤ j → j < n → ∀ s, (ms j).takes (ms (j + 1)) s o (.place p) = false

/-- The outstanding case names a concrete first take strictly after the
use turn. The turn itself always has the leading use as a witness. -/
structure LaterTake (c : C) (env : Env) (ms : Nat → Machine P) (a j : Nat)
    (o : ObjId) (p : Place) (s : StepSource) : Prop where
  later : a < j
  earlier : Untaken ms a j o p
  held : (ms j).heldAt o (.place p) = true
  step : stepAt c env (ms j) s = some (ms (j + 1))
  takes : (ms j).takes (ms (j + 1)) s o (.place p) = true

/-- A first take left open by the transfer argument must expose a
particular unordered write or a join outside the user's home. Neither
alternative needs a read of the holder by the borrower. -/
theorem LaterTake.classify {j : Nat} {s : StepSource}
    (take : LaterTake c env ms a j o p s)
    (run : RunTo c env ms n) (turns : Turns c env J V den ms n) (lt : j < n)
    (lead : LeadingUse (ms a) (ms (a + 1)) i)
    (bad : ¬ Comes (ms j) (ms (j + 1)) i) :
    ∃ e, (ms j).trace[i]? = some e ∧ e.kind.isUse = true ∧
      ((∃ l d w, (ms j).trace.size ≤ l ∧ (ms (j + 1)).trace[l]? = some d ∧
        d.kind = .access w ∧ w.writes = true ∧ w.place.covers p = true ∧
        ¬ HappensBefore (ms (j + 1)).trace i l) ∨
       ∃ z name l, p.root = .binding (z, 0) name ∧ Joins (ms j) (ms (j + 1)) s.concerns z l ∧
         ¬ Home (ms (j + 1)) s.concerns z e.strand) := by
  have jn := Nat.le_of_lt lt
  have t := turns j lt s take.step
  obtain ⟨_, e, hi, use, _⟩ := lead
  have pre := prefix_of_reaches (run.started (Nat.le_trans take.later jn)) (run.reaches take.later jn)
  have old := at_longer pre hi
  refine ⟨e, old, use, ?_⟩
  have takes := take.takes
  simp only [Machine.takes, Bool.or_eq_true] at takes
  rcases takes with acc | root
  · obtain ⟨d, mem, ok⟩ := List.any_eq_true.mp acc
    cases kind : d.kind with
    | access w =>
      simp only [kind, Bool.and_eq_true] at ok
      obtain ⟨l, low, hl⟩ := step_index mem
      refine .inl ⟨l, d, w, low, hl, kind, ok.1, ok.2, ?_⟩
      intro hb
      obtain ⟨k, first, order⟩ := lead_before t.reach take.step (StrandTrace.inside old)
        low hl (use_of_access kind) (fun _ eq => by rw [kind] at eq; cases eq) hb
      exact bad (.inl ⟨k, first, .inr order⟩)
    | _ => simp [kind] at ok
  · cases r : p.root with
    | binding act name =>
      obtain ⟨z, num⟩ := act
      simp only [r, Bool.and_eq_true, beq_iff_eq] at root
      obtain ⟨zero, events⟩ := root
      subst num
      obtain ⟨d, mem, kind⟩ := List.any_eq_true.mp events
      have join : ∃ d ∈ stepEvents (ms j) (ms (j + 1)), d.kind = .join z :=
        ⟨d, mem, beq_iff_eq.mp kind⟩
      obtain ⟨l, joins⟩ := joins_of t join
      refine .inr ⟨z, name, l, rfl, joins, fun home => ?_⟩
      exact bad (.inr ⟨StrandTrace.inside old, ⟨z, join⟩,
        fun _ _ low hd used => join_then t joins old home low hd used⟩)
    | _ => simp [r] at root

/-- A delayed take of a state holder can fail to follow the leading
use only in a sibling of the very same atomic statement. The state
itself need not have been read in the use turn. Keep the real writer
and its release classification for the permission comparison. -/
theorem LaterTake.state_sibling {j : Nat} {s src : StepSource} {u : ObjId} {x : Strand P}
    (take : LaterTake c env ms a j o p s)
    (run : RunTo c env ms n) (turns : Turns c env J V den ms n) (lt : j < n)
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (look : (ms a).strand? src.concerns = some x) (active : x.completed = false)
    (holds : u ∈ x.reach.holding) (root : p.root = .state u)
    (bad : ¬ Comes (ms j) (ms (j+1)) i) :
    ∃ t z e l d w, t < (ms a).trace.size ∧
      StateOrder.InStatement (ms (j+1)) u t i z e ∧
      StateOrder.InStatement (ms (j+1)) u t l z d ∧
      (ms j).trace.size ≤ l ∧ d.kind = .access w ∧ w.writes = true ∧
      w.place.covers p = true ∧ (ms (j+1)).objectReleaseAt l = false ∧
      Apart (ms (j+1)) e.origin d.origin := by
  obtain ⟨e, old, use, ⟨l, d, w, low, hd, kind, write, covers, unordered⟩ |
    ⟨_, _, _, binding, _⟩⟩ := take.classify run turns lt lead bad
  · have aj := take.later
    have on : StepOn c env (ms (j+1)) (ms a) (ms (a+1)) src :=
      ⟨run.started (by omega), move, run.reaches (by omega) lt⟩
    obtain ⟨t, z, early, all⟩ := StateOrder.held_uses on look active holds
    obtain ⟨start, b, hb, used, _, first⟩ := lead
    have one := all i b start hb used fun q y lo less hq r => (first q y lo less hq r).2
    have turn := turns j lt s take.step
    have eq := Option.some.inj (one.here.symm.trans (at_longer turn.pre old))
    subst b
    have state := (covers_root covers).symm.trans root
    have story := StateOrder.history turn u
    have strands := StateOrder.strandsAt turn.next
    have less := Nat.lt_of_lt_of_le (StrandTrace.inside old) low
    have later := StateOrder.classified turn.next hd kind state
    have access := use_of_access kind
    apply Classical.byContradiction
    intro no
    apply unordered
    refine StateOrder.statement_then strands story one use hd less access later ?_
    intro t' z' two apart
    by_cases same : t = t'
    · subst t'
      have eq := Option.some.inj (two.effect.symm.trans one.effect)
      subst z'
      exact no ⟨t, z, e, l, d, w, early, one, two, low, kind, write, covers,
        two.no_release story kind state, apart⟩
    · exact unordered (StateOrder.between strands story one two same less use access)
  · rw [root] at binding
    cases binding

/-- Reduce failure of the lifetime argument to the first intervening
take on this very history. No later lookup can erase that take. -/
theorem borrow_cut (run : RunTo c env ms n) (good : Good c env J V den (ms n))
    (last : Shorter (P := P) c env J V den (ms n).trace.size)
    (lead : LeadingUse (ms a) (ms (a + 1)) i) (before : a ≤ n)
    (initial : (ms a).liveAt o = true) (held : (ms a).heldAt o (.place p) = true)
    (plain : Plain (.place p)) (running : (ms n).ended = none) (live : (ms n).liveAt o = true) :
    (Untaken ms a n o p ∧ (ms n).heldAt o (.place p) = true) ∨
    (a < n ∧ Kept c env (ms n) o i) ∨
    ∃ j < n, ∃ s, LaterTake c env ms a j o p s ∧ ¬ Comes (ms j) (ms (j + 1)) i := by
  have start := run.started before
  have first := Nat.le_trans (start_size start) lead.1
  have there : (ms a).obj? o ≠ none := by
    obtain ⟨ob, get, _⟩ := there_of_live initial
    rw [get]
    exact nofun
  suffices ∀ k, a ≤ k → k ≤ n → (ms k).ended = none → (ms k).liveAt o = true →
      (Untaken ms a k o p ∧ (ms k).heldAt o (.place p) = true) ∨
      (a < k ∧ Kept c env (ms k) o i) ∨
      ∃ j < k, ∃ s, LaterTake c env ms a j o p s ∧ ¬ Comes (ms j) (ms (j + 1)) i from
    this n before (Nat.le_refl _) running live
  intro k le
  induction le with
  | refl =>
    exact fun _ _ _ => .inl ⟨fun _ lo hi => absurd hi (Nat.not_lt_of_ge lo), held⟩
  | @step k le ih =>
    intro bound runs alive
    obtain ⟨s, step⟩ := run.2 k bound
    have kn := Nat.le_of_succ_le bound
    have reached := run.started kn
    have g := good.back (run.started bound) (run.reaches bound (Nat.le_refl _))
    have t := g.turn reached step
    have was := live_before reached step alive (stays start (run.reaches le kn) there)
    rcases ih kn t.running was with ⟨untaken, here⟩ | ⟨lt, kept⟩ | ⟨j, lt, w⟩
    · cases take : (ms k).takes (ms (k + 1)) s o (.place p) with
      | false =>
        have next := (HandleSteps.holders_lose reached step (.place p) here).resolve_right
          (by rw [take]; exact Bool.false_ne_true)
        refine .inl ⟨?_, next⟩
        intro j lo hi src
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
        · exact take
        · exact untaken j lo lt src
      | true =>
        right
        by_cases order : Comes (ms k) (ms (k + 1)) i
        · exact .inl ⟨Nat.lt_succ_of_le le, taken_kept t runs was alive here plain take first order⟩
        · have later : a < k := Nat.lt_of_le_of_ne le (by
            intro eq
            subst k
            exact order (.inl ⟨i, lead, .inl rfl⟩))
          exact .inr ⟨k, Nat.lt_succ_self _, s, ⟨later, untaken, here, step, take⟩, order⟩
    · obtain ⟨_, _, hi, _⟩ := lead
      have old := Nat.lt_of_lt_of_le (StrandTrace.inside hi)
        (size_le (run.started (Nat.le_trans lt kn)) (run.reaches lt kn))
      exact .inr (.inl ⟨Nat.lt_succ_of_lt lt, kept_next g t
        (last.mono (size_le (run.started bound) (run.reaches bound (Nat.le_refl _)))) runs was alive first old kept⟩)
    · exact .inr (.inr ⟨j, Nat.lt_succ_of_lt lt, w⟩)

/-- At a lifetime end, either the use is ordered or a specific later
take on the strict prefix still needs a comparison. The end step itself
needs neither race freedom nor an order assumption on its result. -/
theorem borrow_life (run : RunTo c env ms n)
    (last : Shorter (P := P) c env J V den (ms n).trace.size)
    {v : Machine P} {src : StepSource} (t : Turn c env J V den (ms n) v src)
    (lead : LeadingUse (ms a) (ms (a + 1)) i) (before : a < n)
    (initial : (ms a).liveAt o = true) (held : (ms a).heldAt o (.place p) = true)
    (plain : Plain (.place p)) {l : Nat} {d : Event} {b : Bool}
    (low : (ms n).trace.size ≤ l) (hl : v.trace[l]? = some d) (ends : d.kind = .endOfLife o b) :
    HappensBefore v.trace i l ∨
    ∃ j < n, ∃ s, LaterTake c env ms a j o p s ∧ ¬ Comes (ms j) (ms (j + 1)) i := by
  have good : Good c env J V den (ms n) :=
    ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩
  refine Or.symm (Classical.or_iff_not_imp_left.mpr ?_)
  intro no
  refine life_of_holder_or_end t (fun live => ?_) low hl ends
  rcases borrow_cut run good last lead (Nat.le_of_lt before) initial held plain t.running live with
    ⟨_, here⟩ | ⟨_, kept⟩ | bad
  · exact .inl ⟨_, here⟩
  · exact kept.imp (fun ⟨h, here, _⟩ => ⟨h, here⟩) id
  · exact absurd bad no

end Kernel.HolderOrder
