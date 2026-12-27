import Whitefoot.CallProof.Beginnings
import Whitefoot.CallProof.CallReach
import Whitefoot.OwnProofs.CallMoves
import Whitefoot.OwnProofs.RowSteps

/-!
# What no write of a call has covered is as it was when the callee began [EFF-2]

`S` is a store an execution had, `D` holds of places, and `Z` of the roots of
interest. Where each write made since `S` at a root of `Z` lies under a place of
`D`, a place at such a root that no place of `D` covers has one node in `S` and
now (`SameNode`). Whether a write lies there can rest on what held before it, so
both are shown together: over the accesses of one row (`row_outside`) and over
the turns of a call (`outside_kept`). Each write of a call at a root that was
there before it is one of a row the call's strand runs, or of a place such a row
gave a call for its results or named to the host (`CallWrites.Ongoing.Named`),
so those two kinds are what a use answers for.
-/

namespace Kernel
namespace CallProof

open CallWrites
open FrameStep (Edits WrittenAt)

variable {C P : Type}

theorem SameNode.refl (S : Store) (p : Place) : SameNode S S p := rfl

theorem SameNode.trans {S s t : Store} {p : Place} (h : SameNode S s p) (k : SameNode s t p) : SameNode S t p :=
  Eq.trans h k

/-- At each root of `Z`, a place that no place of `D` covers has one node in
the two stores. -/
def KeptOutside (Z : Root → Prop) (D : Place → Prop) (S s : Store) : Prop :=
  ∀ q, Z q.root → ¬ UnderWritten D q → SameNode S s q

/-- Each write at a root of `Z` lies under a place of `D`. -/
def WritesUnder (Z : Root → Prop) (D : Place → Prop) (accs : List Access) : Prop :=
  ∀ a ∈ accs, a.writes = true → Z a.place.root → UnderWritten D a.place

variable {Z : Root → Prop} {D : Place → Prop} {S : Store}

/-- One put at a place under `D`, or at no root of `Z`, keeps what is outside. -/
theorem KeptOutside.put {s t : Store} {p : Place} {w : Option Held} (h : KeptOutside Z D S s)
    (put : s.put p w = some t) (under : Z p.root → UnderWritten D p) : KeptOutside Z D S t := by
  intro q hq out
  refine (h q hq out).trans (Eq.symm (StateProof.FollowsProof.node_put put ?_))
  cases over : p.covers q with
  | false => rfl
  | true =>
    have root : q.root = p.root := (ov_covers_iff.mp over).1
    exact absurd ((under (root ▸ hq)).trans over) out

/-- Writes at one root, each under a place of `D`, keep what is outside there. -/
theorem kept_edits {W : Place → Option Held → Prop} {r : Root} {s t : Store} (ed : Edits W r s t)
    (under : ∀ p w, W p w → p.root = r → UnderWritten D p) {q : Place} (root : q.root = r)
    (out : ¬ UnderWritten D q) : SameNode s t q := by
  induction ed with
  | refl => exact .refl _ _
  | @put t u p w _ here at_ put ih =>
    refine ih.trans (Eq.symm (StateProof.FollowsProof.node_put put ?_))
    cases over : p.covers q with
    | false => rfl
    | true => exact absurd ((under p w here at_).trans over) out
  | @same t u _ eq ih =>
    refine ih.trans ?_
    unfold SameNode ownedAt
    rw [FrameStep.get?_of_root (t := t) (t' := u) (by rw [root]; exact eq)]

/-- **Over a row.** `start` runs from the store `initial`, where what is outside
is as in `S`. If each write lies under `D` wherever those before it do and what
is outside was still kept, all of them do, and what is outside is kept. -/
theorem row_outside {r : StrandReach} {point : P} {start : Row P} {initial final : Store} {events : List RowEvent}
    {ctl : Control P} (ok : execRow r start initial [] = .ok final events ctl) (base : KeptOutside Z D S initial)
    (placed : ∀ (k : Nat) (a : Access) (now : Store), (RowEvent.accesses events)[k]? = some a →
      start.storeBefore r point initial k = some now → a.writes = true → Z a.place.root → KeptOutside Z D S now →
      WritesUnder Z D ((RowEvent.accesses events).take k) → UnderWritten D a.place) :
    KeptOutside Z D S final ∧ WritesUnder Z D (RowEvent.accesses events) := by
  refine execRow_induction r start initial final events ctl ok
    (fun s acc => KeptOutside Z D S s ∧ WritesUnder Z D (RowEvent.accesses acc)) ⟨base, fun a ha => ?_⟩ ?_
  · simp [RowEvent.accesses] at ha
  · intro row s acc a added next t path move rest old
    obtain ⟨kept, under⟩ := old
    obtain ⟨more, all⟩ := own_execRow_extends r _ _ _ _ _ _ rest
    have accs : RowEvent.accesses events = RowEvent.accesses acc ++ a :: RowEvent.accesses more := by
      rw [all, RowEvent.accesses_append, RowEvent.accesses_append, move.one_access, List.append_assoc]
      rfl
    have here : (RowEvent.accesses events)[(RowEvent.accesses acc).length]? = some a := by
      rw [accs, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have before : (RowEvent.accesses events).take (RowEvent.accesses acc).length = RowEvent.accesses acc := by
      rw [accs, List.take_left]
    have this : a.writes = true → Z a.place.root → UnderWritten D a.place := fun writes root =>
      placed _ a s here (path.storeBefore (point := point)) writes root kept (before.symm ▸ under)
    refine ⟨?_, fun b hb writes root => ?_⟩
    · rcases move.storeEffect with ⟨same, _⟩ | ⟨v, put, kind, _⟩
      · rw [same]
        exact kept
      · exact kept.put put (this (by simp [Access.writes, kind]))
    · rw [RowEvent.accesses_append, move.one_access] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact under b hb writes root
      · obtain rfl := List.mem_singleton.mp hb
        exact this writes root

/-- Each writing access among a step's events, at a root of `Z`, lies under a
place of `D`. -/
def StepUnder (Z : Root → Prop) (D : Place → Prop) (m m' : Machine P) : Prop :=
  ∀ e ∈ stepEvents m m', ∀ a : Access, e.kind = .access a → a.writes = true → Z a.place.root → UnderWritten D a.place

/-! ## Over the turns of a call -/

section
variable [Code C P] {Ty : Type} [DecidableEq Ty] {R : Realized C P Ty} {w : Ongoing R}

/-- The roots a frame below the callee can name that were there in `S`, a
constant's apart, which nothing writes (`reaches_keeps_constants`). -/
def Before (w : Ongoing R) (S : Store) (r : Root) : Prop := w.Old r ∧ Standing r S ∧ ∀ k, r ≠ .constant k

/-- A row's place that a control writes after it: a result's destination, or
what a host call names. -/
def ControlUnder (Z : Root → Prop) (D : Place → Prop) : Control P → Prop
  | .call _ _ dests _ => ∀ d ∈ dests, Z d.root → UnderWritten D d
  | .host _ _ _ dest writes _ => ∀ d ∈ dest :: writes, Z d.root → UnderWritten D d
  | _ => True

/-- A row the call's strand runs at machine `m` writes only under `D`, and so
does what its control writes. -/
def RowUnder (w : Ongoing R) (Z : Root → Prop) (D : Place → Prop) (m : Machine P) : Prop :=
  ∀ st f store evs ctl, RunningFrame R.code R.env m w.call.strand st f → R.result m st f = .ok store evs ctl →
    WritesUnder Z D (RowEvent.accesses evs) ∧ ControlUnder Z D ctl

/-- The event of a write that is named (`Ongoing.Named`) lies under `D`. -/
theorem named_under {m : Machine P} (reach : R.Reached m)
    (saves : w.Saves (fun d => Before w S d.root → UnderWritten D d) m) (rows : RowUnder w (Before w S) D m)
    {e : Event} (named : w.Named m e) {a : Access} (kind : e.kind = .access a) (writes : a.writes = true)
    (root : Before w S a.place.root) : UnderWritten D a.place := by
  have placed : ∀ {d : Place}, e.kind = .access { kind := .write, place := d } → a.place = d := by
    intro d eq
    rw [kind] at eq
    cases eq
    rfl
  cases named with
  | apart h => exact absurd (.inl root.1) (h.2.1 a kind fun read => by simp [Access.writes, read] at writes)
  | @row st f store evs ctl ev run res mem same =>
    rw [kind] at same
    cases ev with
    | access x v =>
      cases same
      exact (rows st f store evs ctl run res).1 a (List.mem_filterMap.mpr ⟨_, mem, rfl⟩) writes root
    | refBind => cases same
  | saved run res shape act mem same =>
    obtain ⟨y, above, g, there, frames, act', saved, _⟩ := saves
    obtain rfl := Option.some.inj (run.2.2.1.symm.trans there)
    have order := StackOrder.activationOrder reach (List.mem_of_find?_eq_some there)
    rw [shape] at frames order
    cases above with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj frames
      have older := (List.pairwise_cons.mp order).1 _ (List.mem_append_right _ List.mem_cons_self)
      exact (Nat.lt_irrefl w.call.act.2 (by have lt := older.2; rwa [act, act'] at lt)).elim
    | cons k above =>
      obtain ⟨rfl, _⟩ := List.cons.inj frames
      rw [placed same] at root ⊢
      exact saved _ List.mem_cons_self _ mem root
  | host run res mem same =>
    rw [placed same] at root ⊢
    exact (rows _ _ _ _ _ run res).2 _ mem root
  | awaited found mode mem same =>
    obtain ⟨y, above, g, there, _, _, _, _, hosts⟩ := saves
    obtain rfl := Option.some.inj (found.symm.trans there)
    rw [placed same] at root ⊢
    exact hosts _ _ _ _ _ mode _ mem root

/-- What is kept at one machine of a call: the call is under way, the roots of
before it are there, what no place of `D` covers in them is as it was, and each
place that is yet to be written lies under `D`. -/
structure CallKept (w : Ongoing R) (D : Place → Prop) (S : Store) (m : Machine P) : Prop where
  under : w.At m
  standing : ∀ r, Before w S r → Standing r m.store
  outside : KeptOutside (Before w S) D S m.store
  saves : w.Saves (fun d => Before w S d.root → UnderWritten D d) m

/-- One turn of a call: where the row of its strand writes only under `D`, so
does the whole step, and what is outside is kept. -/
theorem CallKept.turn {m m' : Machine P} {src : StepSource} (h : CallKept w D S m)
    (start : Reaches R.code R.env (Machine.start R.code) m) (next : R.Reached m')
    (step : stepAt R.code R.env m src = some m')
    (stays : ∀ y, m'.strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → m'.ended = none) (rows : RowUnder w (Before w S) D m) :
    CallKept w D S m' ∧ StepUnder (Before w S) D m m' := by
  have here : R.Reached m := next.earlier start (.tail (.refl _) step)
  have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches start (FrameStep.inv_start R.code)) step
  have calls : ∀ {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P},
      RunningFrame R.code R.env m w.call.strand st f → R.result m st f = .ok store evs ctl →
      ControlUnder (Before w S) D ctl := fun run res => (rows _ _ _ _ _ run res).2
  -- Every kind of step says where its events are from.
  have parts : w.At m' ∧ (∀ r, Before w S r → Standing r m'.store) ∧
      w.Saves (fun d => Before w S d.root → UnderWritten D d) m' ∧ StepUnder (Before w S) D m m' := by
    have all : ∀ {new : List Event}, m'.trace = m.trace ++ new.toArray → (∀ e ∈ new, w.Named m e) →
        StepUnder (Before w S) D m m' := by
      intro new grows named e he a kind writes root
      rw [StepCounts.stepEvents_append (new := new) (by rw [grows]; simp)] at he
      exact named_under here h.saves rows (named e he) kind writes root
    cases src with
    | strand s =>
      have byStep : stepBy R.code R.env m s = some m' := step
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
      obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
      have run := allAgree_of_agreeing returnAgrees R m here
      have from_ : R.StepFrom m s st m' := ⟨here, run.agree, found, byStep, run.share, run, next.2.2.2.2⟩
      obtain ⟨new, grows, named⟩ := h.under.names from_ stays goes
      exact ⟨(h.under.step from_ stays goes).1, fun r old => h.under.standing from_ old.1 (h.standing r old),
        h.saves.step h.under.depth from_ stays
          (fun f store evs entry args ds resume run res d hd => calls run res d hd)
          (fun f store evs name args d ws nxt run res q hq => calls run res q hq), all grows named⟩
    | host s =>
      obtain ⟨new, grows, named⟩ := h.under.produced_names here step
      exact ⟨(h.under.production here step).1, fun r old => (h.under.produce here step old.1 (h.standing r old)).1,
        h.saves.production step, all grows named⟩
    | terminate =>
      obtain ⟨status, _, _, strands, _, _, store, trace⟩ := stepAt_terminate step
      have path : ReachesAbove R.code R.env w.call.strand w.call.depth m m' :=
        .step _ _ _ .terminate step stays (.refl _)
      refine ⟨(h.under.steps start path next goes).1, fun r old => by rw [store]; exact h.standing r old, ?_, ?_⟩
      · obtain ⟨y, above, g, there, rest⟩ := h.saves
        refine ⟨y, above, g, ?_, rest⟩
        show strandAt m'.strands w.call.strand = some y
        rw [strands]
        exact there
      · intro e he a kind
        rw [StepCounts.stepEvents_append (new := [_]) (by rw [trace (ExitHistory.recording here)]; simp)] at he
        rw [List.mem_singleton.mp he] at kind
        cases kind
  obtain ⟨under, standing, saves, writes⟩ := parts
  refine ⟨⟨under, standing, fun q old out => (h.outside q old out).trans ?_, saves⟩, writes⟩
  refine kept_edits (rel.edits q.root fun act name eq =>
    ⟨h.standing _ old act name eq, standing _ old act name eq⟩) (fun p w here at_ => ?_) rfl out
  obtain ⟨e, he, a, kind, isWrite, rfl, _⟩ := here
  exact writes e he a kind isWrite (at_ ▸ old)

/-- **Over the turns of a call.** From turn `j`, at which the call is under way
and whose store is `S`, to turn `n`: if the row of the call's strand writes only
under `D` at each turn, wherever the steps before it wrote only there and what is
outside was still kept, then every step does, and what is outside is kept. -/
theorem outside_kept {ms : Nat → Machine P} {p j : Nat} (run : RunTo R.code R.env ms p) (reach : R.Reached (ms p))
    (begun : CallKept w D S (ms j))
    (stays : ∀ i, j < i → i ≤ p → ∀ y, (ms i).strand? w.call.strand = some y → w.call.depth < y.frames.length)
    (goes : w.below = [] → ∀ i, i ≤ p → (ms i).ended = none)
    (rows : ∀ i, j ≤ i → i ≤ p → (∀ i', j ≤ i' → i' ≤ i → CallKept w D S (ms i')) →
      (∀ i', j ≤ i' → i' < i → StepUnder (Before w S) D (ms i') (ms (i' + 1))) → RowUnder w (Before w S) D (ms i)) :
    ∀ n, j ≤ n → n ≤ p → CallKept w D S (ms n) ∧
      ∀ i, j ≤ i → i < n → StepUnder (Before w S) D (ms i) (ms (i + 1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro le upto
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact ⟨begun, fun i hi hn => absurd (Nat.lt_of_le_of_lt hi hn) (Nat.lt_irrefl _)⟩
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have le' : j ≤ n := by omega
      have less : n ≤ p := Nat.le_of_succ_le upto
      have old := ih n (Nat.lt_succ_self _) le' less
      have under := rows n le' less
        (fun i' h h' => (ih i' (Nat.lt_succ_of_le h') h (Nat.le_trans h' less)).1) old.2
      obtain ⟨src, step⟩ := run.2 n upto
      have start : Reaches R.code R.env (Machine.start R.code) (ms n) := run.started less
      obtain ⟨next, writes⟩ := old.1.turn start
        (reach.earlier (start.tail step) (run.reaches upto (Nat.le_refl _))) step
        (stays _ (Nat.lt_succ_of_le le') upto) (fun empty => goes empty _ upto) under
      refine ⟨next, fun i hi hn => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | lt'
      · exact writes
      · exact old.2 i hi lt'

end

end CallProof
end Kernel
