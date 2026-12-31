module

public import Whitefoot.ConcurrencyProof.BorrowOrder

/-! # Creation before a borrowed use [EXEC-4]

A use through a reference reads no handle in its own step. What puts it after
the creation of the object is the last placement of each holder on its route:
a write over the holder, or the start of the activation whose binding it is.
A handle inside a frozen value has the creation of its container instead.
Compare the placement with the use by the holder's layers, on the endpoint of
the step that makes the use. That endpoint may still have a race.
-/

@[expose] public section


namespace Kernel.FrozenBorrow.Order

open HandleOrder
open StrandOrder (same_hb hb_trans)
open StrandTrace (inside)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {m n m₀ m₁ : Machine P} {src s : StepSource} {i j k l : Nat}
  {d e : Event} {w : Access} {p : Place} {o u : ObjId} {act : ActId} {name : String}
  {ls : List Link} {bounds : MemberSite P → Frame P → List Place → Prop}

theorem factsOf (t : Turn c env J V den m n src) : Facts c env J V den n :=
  ⟨t.next, t.sound, t.faithful.positions, t.faithful.sites, t.permitted, t.faithful.names⟩

/-- The placement and the use are no siblings: the writer's own cover is the
trace's, and the holder's is its layers. -/
theorem notApart (t : Turn c env J V den m n src) (hd : n.trace[l]? = some d)
    (kind : d.kind = .access w) (write : w.writes = true) (cov : w.place.covers p = true)
    (program : n.objectReleaseAt l = false)
    (listed : Layers c env V den bounds n e.origin p) : ¬ Apart n d.origin e.origin := by
  intro apart
  have actual : EnclosingCover V den n d.origin w :=
    fun z k h tk pre => t.faithful.covered l d w z k hd kind program h tk pre
  exact Bool.noConfusion (cov.symm.trans
    (sibling (factsOf t) listed hd kind write program actual (StateOrder.apart_symm apart)))

/-- A leading use of the step that wrote over a binding happens before a later
use of the binding's contexts, which need not read it. -/
theorem writtenBinding (t : Turn c env J V den m n src) (on : StepOn c env m m₀ m₁ s)
    (low : m₀.trace.size ≤ l) (hl : m₁.trace[l]? = some d) (kind : d.kind = .access w)
    (write : w.writes = true) (cov : w.place.covers p = true) (root : p.root = .binding act name)
    (lead : LeadingUse m₀ m₁ k) (new : m.trace.size ≤ j) (hj : n.trace[j]? = some e)
    (use : e.kind.isUse = true) (same : Ordinary.Same n e.strand act.1)
    (listed : Layers c env V den bounds n e.origin p) : HappensBefore n.trace k j := by
  have pre := StepOn.pre (StepOn.next on t.step)
  have hd := at_longer pre hl
  have bind : w.place.root = .binding act name := (covers_root cov).symm.trans root
  obtain ⟨lowk, b, hk, usek, _⟩ := lead
  have hk' := at_longer pre hk
  obtain ⟨sl, ol⟩ := own_use on.step low hl (use_of_access kind)
  obtain ⟨sk, ok⟩ := own_use on.step lowk hk usek
  have less : k < j := Nat.lt_of_lt_of_le (inside (at_longer (StepOn.pre on) hk)) new
  rcases strandsOrdered C P c env n t.next k j b e less hk' hj usek use with
    before | ⟨x, ne, context, cut⟩ | apart
  · exact before
  · rw [sk.trans sl.symm] at cut
    have iso := startedStrandIsolated C P c env n t.values t.next t.faithful.stayLocal x d w
      act.1 act.2 name ne context (mem_trace hd) kind bind
    exact absurd (iso.trans (same x context).symm) cut
  · rw [ok.trans ol.symm] at apart
    exact absurd apart (notApart t hd kind write cov (binding_program l d w hd kind bind) listed)

/-- A leading use of the step that wrote over a state happens before a later
use in a statement on it. The two can be in one statement or in two. -/
theorem writtenState (t : Turn c env J V den m n src) (on : StepOn c env m m₀ m₁ s)
    (low : m₀.trace.size ≤ l) (hl : m₁.trace[l]? = some d) (kind : d.kind = .access w)
    (write : w.writes = true) (cov : w.place.covers p = true) (root : p.root = .state u)
    (lead : LeadingUse m₀ m₁ k) (new : m.trace.size ≤ j) {q : Nat} {z : Event}
    (two : StateOrder.InStatement n u q j z e) (use : e.kind.isUse = true)
    (listed : Layers c env V den bounds n e.origin p) : HappensBefore n.trace k j := by
  have story := StateOrder.history t u
  have strands := StateOrder.strandsAt t.next
  have on' := StepOn.next on t.step
  have pre := StepOn.pre on'
  have hd := at_longer pre hl
  have state : w.place.root = .state u := (covers_root cov).symm.trans root
  obtain ⟨lowk, b, hk, usek, _, none⟩ := lead
  have hk' := at_longer pre hk
  obtain ⟨sl, ol⟩ := own_use on.step low hl (use_of_access kind)
  obtain ⟨sk, ok⟩ := own_use on.step lowk hk usek
  have after : m₁.trace.size ≤ j :=
    Nat.le_trans (HolderOrder.size_le (on.before.tail on.step) on.after) new
  have less : k < j := Nat.lt_of_lt_of_le (inside hk) after
  have lj : l < j := Nat.lt_of_lt_of_le (inside hl) after
  rcases StateOrder.accesses on' low hl kind state with
    ⟨r, y, first, all⟩ | ⟨r, x, _, lowr, hr, made, same⟩ | ⟨r, x, flag, lr, hr, life, _⟩
  · have one := all l d low hl (use_of_access kind) (first l d w low hl kind)
      (StateOrder.access_first on.before on.step hl kind)
    have no : ¬ Apart n d.origin e.origin :=
      notApart t hd kind write cov (one.no_release story kind state) listed
    by_cases before : r ≤ k
    · refine StateOrder.statement_then strands story
        (all k b lowk hk usek before fun a v lo lt hv o' => (none a v lo lt hv o').2)
        usek two.here less use (.statement two) fun _ _ _ => ?_
      rw [ok.trans ol.symm]
      exact no
    · -- The effect on another object of the statement comes before this one.
      have earlier : k < r := Nat.lt_of_not_le before
      have usey : y.kind.isUse = true := by obtain ⟨_, taken⟩ := one.takes; rw [taken]; rfl
      have hy := at_made on' one.effect (Nat.lt_of_le_of_lt one.after (inside hl))
      obtain ⟨sy, oy⟩ := own_use on.step (Nat.le_of_lt (Nat.lt_of_le_of_lt lowk earlier)) hy usey
      refine hb_trans (same_hb earlier hk' one.effect (sk.trans sy.symm))
        (StateOrder.statement_then strands story one.start usey two.here
          (Nat.lt_of_le_of_lt one.after lj) use (.statement two) fun _ _ _ => ?_)
      rw [oy.trans ol.symm]
      exact no
  · have le : k ≤ r := Nat.le_of_not_lt fun more => (none r x lowr more hr u).1 made
    have hr' := at_longer pre hr
    have before := StateOrder.created strands story t.pre t.order hr' made two use
    rcases Nat.eq_or_lt_of_le le with eq | more
    · rw [eq]
      exact before
    · exact hb_trans (same_hb more hk' hr' ((sk.trans sl.symm).trans same.symm)) before
  · -- No statement is left to hold the state once its object's life has ended.
    have hr' := at_longer pre hr
    have dead := story.dead q r z x flag two.effect hr' two.takes life
    obtain ⟨v, y, qv, vr, hy, ends, _⟩ :=
      story.ended q r z x dead two.effect hr' two.takes (.inr ⟨flag, life⟩)
    exact absurd ends (two.running v y (Nat.le_of_lt qv) (Nat.lt_trans vr (Nat.lt_trans lr lj)) hy)

/-- The creation of every object on a route happens before the use, by the
last placement of each ordinary holder and the creation of each container. -/
theorem _root_.Kernel.FrozenBorrow.Chain.created (chain : Chain ls o)
    (t : Turn c env J V den m n src)
    (new : m.trace.size ≤ j) (hj : n.trace[j]? = some e) (use : e.kind.isUse = true)
    (quiet : ∀ r x, m.trace.size ≤ r → r < j → n.trace[r]? = some x → ∀ v, x.kind ≠ .atomicEnd v) :
    (∀ l ∈ ls, l.atStore m.store ∧ m.liveAt l.obj = true) →
    (∀ l ∈ ls, ∀ u, l.place.root = .state u →
      ∃ x, m.strand? src.concerns = some x ∧ x.completed = false ∧ u ∈ x.reach.holding) →
    (∀ l ∈ ls, BindingOrigin m src.concerns l.place) → Covers c env V den bounds n j ls →
    ∀ (i : Nat) (d : Event), m.trace[i]? = some d → d.kind = .create o → HappensBefore n.trace i j := by
  have g : HolderOrder.Good c env J V den m :=
    ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩
  induction chain with
  | first l base =>
    intro links holding origin covers i d hi made
    have mem : l ∈ [l] := List.mem_cons_self
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · exact early t old hi new hj
    obtain ⟨found, live⟩ := links l mem
    have held : m.heldAt l.obj (.place l.place) = true :=
      decide_eq_true (show m.store.get? l.place = some (.owned (.handle l.obj)) from found)
    have w := HolderOrder.creations_settled g t.running live first hi made held
    have listed := covers l mem base e hj
    rcases base with ⟨act, name, root⟩ | ⟨u, root⟩
    · simp only [SettledFor, root] at w
      obtain ⟨same, near⟩ := (origin l mem).atEvent t.reach t.step (.refl _) found root new hj use
      rcases w with ⟨m₀, m₁, s, q, k, b, a, on, low, hq, kq, write, cov, lead, before⟩ |
        ⟨m₀, m₁, s, k, b, on, absent, begun, hk, strand, usek, before⟩
      · exact (before.longer t.pre).to
          (writtenBinding t on low hq kq write cov root lead new hj use same listed)
      · have hk' := at_longer (StepOn.pre on) hk
        exact (before.longer t.pre).to (activationBefore on.before on.step (on.after.tail t.step) absent begun
          (Nat.lt_of_lt_of_le (inside hk') new) (inside hk) (at_longer t.pre hk') hj strand usek use
          (fun z _ context => same z context) near)
    · simp only [SettledFor, root] at w
      obtain ⟨x, look, active, holds⟩ := holding l mem u root
      have step : StepOn c env n m n src := ⟨t.reach, t.step, .refl _⟩
      obtain ⟨q, z, _, all⟩ := StateOrder.held_uses step look active holds
      obtain ⟨m₀, m₁, s, r, k, b, a, on, low, hr, kr, write, cov, lead, before⟩ := w
      exact (before.longer t.pre).to
        (writtenState t on low hr kr write cov root lead new (all j e new hj use quiet) use listed)
  | @inner tail u l outer root ih =>
    intro links holding origin covers i d hi made
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · exact early t old hi new hj
    obtain ⟨found, live⟩ := links l List.mem_cons_self
    have held : m.heldAt l.obj (.place l.place) = true :=
      decide_eq_true (show m.store.get? l.place = some (.owned (.handle l.obj)) from found)
    have w := HolderOrder.creations_settled g t.running live first hi made held
    simp only [SettledFor, root] at w
    obtain ⟨k, b, hk, container, before⟩ := w
    exact (before.longer t.pre).to (ih (fun x h => links x (List.mem_cons_of_mem _ h))
      (fun x h => holding x (List.mem_cons_of_mem _ h)) (fun x h => origin x (List.mem_cons_of_mem _ h))
      (fun x h => covers x (List.mem_cons_of_mem _ h)) k b hk container)

/-- An access through a retained route happens after the creation of the
object it reaches. No event of the route's holders is an input. -/
theorem Retaining.created (held : Retaining m src.concerns ls o)
    (t : Turn c env J V den m n src) (new : m.trace.size ≤ j) (hj : n.trace[j]? = some e)
    (kind : e.kind = .access w) (covers : Covers c env V den bounds n j ls)
    (hi : m.trace[i]? = some d) (made : d.kind = .create o) : HappensBefore n.trace i j :=
  held.path.chain.created t new hj (use_of_access kind)
    (StateOrder.access_first t.reach t.step hj kind)
    held.path.links held.holding held.origin covers i d hi made

end Kernel.FrozenBorrow.Order
