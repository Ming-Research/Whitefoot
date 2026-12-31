module

public import Whitefoot.ConcurrencyProof.HandlePlaces
public import Whitefoot.ConcurrencyProof.HandleTurns
public import Whitefoot.ConcurrencyProof.StepKeeps

/-! # What a join takes comes before the uses of its step (#1950)

A join ends the first activation of each strand it joins and takes the
strand's result, without an access to either. What was seen at a binding of
such an activation, or came before a use of the strand, happens before the
join all the same: the witness is an event of the strand that joins
(`Home`), or of one under the joined strand, whose events all happen before the
join (`StrandOrder.Under.up`). The step records its joins before its uses, so
the witness happens before each of those (`join_then`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace HolderOrder

open HandleOrder
open Lineage (Present Reserved Owner lastChild sameEdge lengthLe)
open StrandTrace (inside Log)
open StrandOrder (hb_trans same_hb Under)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {m m' m₀ m₁ : Machine P} {src : StepSource} {i j k l : Nat} {e d : Event} {a : Access}
  {p : Place} {o : ObjId} {r s z : StrandId}

/-! ## Climbing to a strand between two others -/

/-- A strand that lies between a strand and one it is under is under it. -/
theorem within {y : StrandId} (log : Log m) (h : Under m y z) (here : Present m s) (above : y <+: s)
    (below : s <+: z) : Under m s z := by
  induction h with
  | self =>
    obtain rfl : s = y := Lineage.equal below (lengthLe above)
    exact .self
  | member look is _ ih =>
    obtain ⟨o, j, rfl, own⟩ := log.parent look is
    rcases lastChild below with sub | rfl
    · exact .member look is (ih (own.longest s here sub))
    · exact .self

/-- A strand under another's id is under it where no context separates them. -/
theorem under_home (log : Log m) (hz : Present m z) (hs : Present m s) (pre : s <+: z)
    (home : ∀ x, x ≠ [] → IsContext m x → x <+: z → x <+: s) : Under m s z := by
  obtain ⟨y, context, under⟩ := StrandOrder.top log z.length z (Nat.le_refl _) hz
  refine within log under hs ?_ pre
  by_cases ne : y = []
  · subst ne
    exact List.nil_prefix
  · exact home y ne context (under.pre log)

/-! ## A step that joins a strand -/

/-- The step from `m` to `m'` of strand `r` joins strand `s` in event `l`. -/
structure Joins (m m' : Machine P) (r s : StrandId) (l : Nat) : Prop where
  low : m.trace.size ≤ l
  here : ∃ d, m'.trace[l]? = some d ∧ d.strand = r ∧ d.kind = .join s
  first : ∀ i e, m.trace.size ≤ i → i < l → m'.trace[i]? = some e → ∃ v, e.kind = .join v
  starter : Present m r
  child : ∃ o j, s = o ++ [j] ∧ Owner m r o
  done : ∃ y, m'.strand? s = some y ∧ y.completed = true
  last : ∀ i e, m'.trace[i]? = some e → e.strand = s → i < l

theorem joins_of (t : Turn c env J V den m m' src) (join : ∃ e ∈ stepEvents m m', e.kind = .join s) :
    ∃ l, Joins m m' src.concerns s l := by
  obtain ⟨e, mem, kind⟩ := join
  obtain ⟨r, x, ids, cells, next, rfl, look, owes, mode, member⟩ :=
    HandleSteps.join_source t.reach t.step mem kind
  have was : x.mode.joins s = true := by
    rw [mode]
    exact List.contains_iff_mem.mpr member
  have live : StepSource.strand r ≠ .terminate := fun h => by cases h
  have inv := FrameStep.inv_reaches t.reach (FrameStep.inv_start c)
  obtain ⟨all, l, d, low, hl, strand, kd, first⟩ :=
    StrandTrace.joinsFirst inv.record t.step live look owes was
  obtain ⟨_, _, mv⟩ := StrandTrace.moves t.reach t.step live
  obtain ⟨y, hy, id⟩ := (FrameReach.struct_reaches t.reach).kids x (List.mem_of_find?_eq_some look) s (.inl was)
  have there : m.strand? s = some y := id ▸ strand?_of_nodup (strandIds_nodup t.reach) hy
  have done := all y there
  obtain ⟨o, j, eq, own⟩ := (StepKeeps.sound t.reach _ x look).kids s (HandleSteps.kids_of (.inl was))
  have ne : s ≠ r := by
    intro same
    rw [same, look] at there
    cases there
    have active : x.completed = false := mv.adds.active r x rfl look
    rw [active] at done
    cases done
  refine ⟨l, low, ⟨d, hl, strand, kd⟩, first, ⟨x, look⟩, ⟨o, j, eq, own⟩,
    ⟨y, StrandSteps.otherKeeps t.reach t.step there ne, done⟩, ?_⟩
  intro i e hi es
  by_cases old : i < m.trace.size
  · omega
  · rcases mv.adds.own i e (by omega) hi with same | ⟨nil, _⟩
    · exact absurd (es.symm.trans same) ne
    · rw [es, eq] at nil
      simp at nil

/-- Strand `z` is the one that joins `s`, or one under the id of `s` that no
context separates from it. -/
def Home (m : Machine P) (r s z : StrandId) : Prop :=
  z = r ∨ s <+: z ∧ ∀ x, x ≠ [] → IsContext m x → x <+: z → x <+: s

/-- Each event before the step of a strand at home happens before each use of
the step. -/
theorem join_then (t : Turn c env J V den m m' src) (joins : Joins m m' src.concerns s l)
    (hk : m.trace[k]? = some e) (home : Home m' src.concerns s e.strand) (low : m.trace.size ≤ i)
    (hi : m'.trace[i]? = some d) (use : d.kind.isUse = true) : HappensBefore m'.trace k i := by
  have log := StrandTrace.logged t.next
  have hk' := at_longer t.pre hk
  obtain ⟨b, hl, strand, kind⟩ := joins.here
  have kl : k < l := Nat.lt_of_lt_of_le (inside hk) joins.low
  have first : HappensBefore m'.trace k l := by
    rcases home with same | ⟨pre, home⟩
    · exact same_hb kl hk' hl (same.trans strand.symm)
    · obtain ⟨y, hy, done⟩ := joins.done
      have under := under_home log (log.known k e hk') ⟨y, hy⟩ pre home
      exact (under.up log hy done hl kind joins.last).2 k e hk' rfl
  have li : l < i := by
    rcases Nat.lt_trichotomy i l with h | h | h
    · obtain ⟨v, eq⟩ := joins.first i d low h hi
      rw [eq] at use
      cases use
    · subst h
      cases Option.some.inj (hl.symm.trans hi)
      rw [kind] at use
      cases use
    · exact h
  exact hb_trans first (same_hb li hl hi (strand.trans (own_use t.step low hi use).1.symm))

/-! ## The strands of the witnesses -/

/-- The strand whose origin a joined strand was started from joins it. -/
theorem starter_of (t : Turn c env J V den m m' src) (joins : Joins m m' src.concerns s l) {x : StrandId}
    {q : Nat} (own : Owner m' z x) (here : Present m' z) (eq : s = x ++ [q]) : z = src.concerns := by
  obtain ⟨y, j, child, first⟩ := joins.child
  have g := StrandTrace.growth t.reach (.step _ _ _ _ t.step (.refl _))
  obtain rfl : y = x := (sameEdge (child.symm.trans eq)).1
  exact own.unique (g.owner first) here (g.present _ joins.starter)

/-- An access to a binding of a joined strand's first activation is one of a
strand at home. -/
theorem access_home (t : Turn c env J V den m m' src) (joins : Joins m m' src.concerns s l) {n : Nat}
    {name : String} (hk : m'.trace[k]? = some e) (kind : e.kind = .access a)
    (root : a.place.root = .binding (s, n) name) : Home m' src.concerns s e.strand := by
  have log := StrandTrace.logged t.next
  obtain ⟨q, near⟩ := StrandOrder.near t.permitted t.next t.faithful e (mem_trace hk) a kind
  have pre : s <+: e.origin ++ [q] := near (s, n) name root
  have own := log.homes k e hk fun v h => by
    rw [kind] at h
    cases h
  obtain ⟨y, hy, _⟩ := joins.done
  rcases lastChild pre with sub | eq
  · exact .inr ⟨own.longest s ⟨y, hy⟩ sub, fun x ne context h =>
      (startedStrandIsolated C P c env m' t.values t.next t.faithful.stayLocal x e a s n name ne context
        (mem_trace hk) kind root).mp h⟩
  · exact .inl (starter_of t joins own (log.known k e hk) eq)

/-- The strand that began a joined strand's first activation is at home. -/
theorem activation_home (t : Turn c env J V den m m' src) (joins : Joins m m' src.concerns s l) {n : Nat}
    {by' : StepSource} (on : StepOn c env m m₀ m₁ by') (absent : ((s, n) : ActId) ∉ m₀.store.acts)
    (begun : ((s, n) : ActId) ∈ m₁.store.acts) : Home m' src.concerns s by'.concerns := by
  have live : by' ≠ .terminate := by
    rintro rfl
    rw [(HandleSteps.terminated on.step).2] at begun
    exact absent begun
  obtain ⟨x, X, mv⟩ := StrandTrace.moves on.before on.step live
  have origin : m₀.originOf by'.concerns = x.origin := by simp [Machine.originOf, mv.before]
  have g := StrandTrace.growth on.before (.step _ _ _ _ on.step (on.after.tail t.step))
  obtain ⟨y, hy, _⟩ := joins.done
  rcases StrandOrder.begun_origin on.before on.step absent begun with eq | ⟨q, eq, _⟩
  · have eq : s = x.origin := Eq.trans eq origin
    have used : Reserved m₀ s := by
      rw [eq]
      exact mv.owner.used
    have pre : s <+: x.origin := by
      rw [← eq]
      exact Lineage.self s
    have under : by'.concerns <+: s := by
      rw [eq]
      exact mv.owner.under
    have same : s = by'.concerns :=
      Lineage.equal (mv.owner.longest s (g.old s used ⟨y, hy⟩) pre) (lengthLe under)
    refine .inr ⟨?_, fun _ _ _ h => ?_⟩
    · rw [← same]
      exact Lineage.self s
    · rw [← same] at h
      exact h
  · rw [origin] at eq
    exact .inl (starter_of t joins (g.owner mv.owner) (g.present _ ⟨x, mv.before⟩) eq)

/-- A guard's strand whose frame selected a binding of a joined strand's first
activation is at home. -/
theorem reader_home (t : Turn c env J V den m m' src) (joins : Joins m m' src.concerns s l) {n : Nat}
    {name : String} (root : p.root = .binding (s, n) name) {by' : StepSource} (on : StepOn c env m m₀ m₁ by')
    {st : Strand P} {f : Frame P} {callers : List (Frame P)} (look : m₀.strand? z = some st)
    (frames : st.frames = f :: callers) (held : m₀.heldAt o (.place p) = true)
    (selects : m₀.selects f.act p) : Home m' src.concerns s z := by
  have path : Reaches c env m₀ m := .step _ _ _ _ on.step on.after
  have every := StrandOrigins.everyone on.before z st look
  have owner := every.origin (FrameStep.inv_reaches on.before (FrameStep.inv_start c)) look
  have origin : m₀.originOf z = f.origin := by simp [Machine.originOf, look, Strand.origin, frames]
  have home := StrandOrigins.homes on.before z st look f (by rw [frames]; exact List.mem_cons_self)
  rw [origin] at owner
  obtain ⟨y, hy, _⟩ := joins.done
  have sub : s <+: f.origin := by
    rw [← home]
    rcases selects with ⟨name', eq⟩ | ⟨name', v, q, stored, listed, covers⟩
    · rw [← (Root.binding.inj (root.symm.trans eq)).1]
      exact Lineage.self s
    · obtain ⟨b, _, at_, near⟩ :=
        (lineage t on.before path).roots.lookup stored q (List.mem_append_left _ listed)
      rw [(Root.binding.inj at_).1]
      exact near (s, n) name ((covers_root covers).symm.trans root)
  have there : Present m₀ s :=
    (StrandTrace.growth on.before (path.tail t.step)).old s (owner.used.above sub) ⟨y, hy⟩
  exact .inr ⟨owner.longest s there sub, fun x ne context h =>
    (guard_home t.values on.before (path.tail t.step) t.faithful.stayLocal look frames root held selects ne
      context).mp h⟩

/-! ## What a join takes -/

/-- What is seen at a binding of a joined strand's first activation happens
before each use of the step. -/
theorem joined_seen (t : Turn c env J V den m m' src) (join : ∃ e ∈ stepEvents m m', e.kind = .join s)
    {n : Nat} {name : String} (root : p.root = .binding (s, n) name) (w : SeenAt c env m o i (.place p))
    (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some d) (use : d.kind.isUse = true) :
    HappensBefore m'.trace i j := by
  obtain ⟨l, joins⟩ := joins_of t join
  simp only [SeenAt, root] at w
  rcases w with ⟨m₀, m₁, by', l', k, e, a, on, lowl, hl, kl, _, covers, lead, before⟩ |
    ⟨m₀, m₁, by', k, e, on, absent, begun, hk, strand, _, before⟩ |
    ⟨m₀, m₁, y, st, f, callers, _, _, _, _, _, k, e, on, look, _, _, frames, _, _, held, selects, lowk, hk, used,
      before⟩
  · obtain ⟨lowk, b, hk, used, _⟩ := lead
    have same : b.strand = e.strand :=
      (own_use on.step lowk hk used).1.trans (own_use on.step lowl hl (use_of_access kl)).1.symm
    refine (before.longer t.pre).to (join_then t joins (at_longer (StepOn.pre on) hk) ?_ low hj use)
    rw [same]
    exact access_home t joins (at_longer t.pre (at_longer (StepOn.pre on) hl)) kl
      ((covers_root covers).symm.trans root)
  · refine (before.longer t.pre).to (join_then t joins (at_longer (StepOn.pre on) hk) ?_ low hj use)
    rw [strand]
    exact activation_home t joins on absent begun
  · refine (before.longer t.pre).to (join_then t joins (at_longer (StepOn.pre on) hk) ?_ low hj use)
    rw [(own_use on.step lowk hk used).1]
    exact reader_home t joins root on look frames held selects

/-- What comes before a use of a joined strand happens before each use of the
step. -/
theorem joined_use (t : Turn c env J V den m m' src) (join : ∃ e ∈ stepEvents m m', e.kind = .join s)
    (w : BeforeUseOf m s i) (low : m.trace.size ≤ j) (hj : m'.trace[j]? = some d)
    (use : d.kind.isUse = true) : HappensBefore m'.trace i j := by
  obtain ⟨l, joins⟩ := joins_of t join
  obtain ⟨k, e, hk, strand, _, before⟩ := w
  refine (before.longer t.pre).to (join_then t joins hk (.inr ⟨?_, fun _ _ _ h => ?_⟩) low hj use)
  · rw [strand]
    exact Lineage.self s
  · rw [strand] at h
    exact h

end HolderOrder
end Kernel
