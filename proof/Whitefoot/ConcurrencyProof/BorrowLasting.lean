module

public import Whitefoot.CallProof.MemberTrace
public import Whitefoot.ConcurrencyProof.BorrowCreation

/-! # Direct and borrowed uses in one induction [EXEC-4]

A step uses an object through a handle it reads or through a route it keeps.
The first kind is seen at a holder. The second has only the holders of its
route. Both last: at every later running machine where the object lives, a
holder is left or a handle end follows the use. That is what the release of a
frozen value and the end of a life need, so the induction on the length of the
trace takes the two together and asks no read of a borrowed use.
-/

@[expose] public section


namespace Kernel.FrozenBorrow.Order

open HandleOrder HandlePlaces
open StrandOrder (hb_trans)
open StrandTrace (inside)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {m n m₀ m₁ : Machine P} {src : StepSource} {i j : Nat}
  {d e : Event} {o : ObjId} {bounds : MemberSite P → Frame P → List Place → Prop}

/-- One route by which the strand reaches `o` at `m` without reading a handle
in the step, with the layers of its ordinary holders at the horizon `n`. Every
layer speaks of this one route. -/
def Supported (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (bounds : MemberSite P → Frame P → List Place → Prop) (n m : Machine P) (actor : StrandId)
    (o : ObjId) : Prop :=
  ∃ ls, Retaining m actor ls o ∧
    ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      Layers c env V den bounds n (m.originOf actor) l.place

/-- A shorter horizon keeps the route. -/
theorem Supported.back {actor : StrandId} {u : Machine P} (sup : Supported c env V den bounds n u actor o)
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n) :
    Supported c env V den bounds m u actor o := by
  obtain ⟨ls, held, layers⟩ := sup
  exact ⟨ls, held, fun l mem base => (layers l mem base).back reach path⟩

/-- The layers of the route are those of each use its step makes. -/
theorem covers_of {ls : List Link} (on : StepOn c env n m₀ m₁ src)
    (layers : ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      Layers c env V den bounds n (m₀.originOf src.concerns) l.place)
    (low : m₀.trace.size ≤ i) (hi : m₁.trace[i]? = some e) (use : e.kind.isUse = true) :
    Covers c env V den bounds n i ls := by
  intro l mem base d hd
  cases Option.some.inj (hd.symm.trans (at_longer (StepOn.pre on) hi))
  rw [(own_use on.step low hi use).2]
  exact layers l mem base

/-- A use through a kept route lasts to every later running machine where its
object lives. -/
theorem Supported.lasting (sup : Supported c env V den bounds m m₀ src.concerns o)
    (g : HolderOrder.Good c env J V den m) (shorter : HolderOrder.Shorter (P := P) c env J V den m.trace.size)
    (on : StepOn c env m m₀ m₁ src) (lead : LeadingUse m₀ m₁ i) (runs : m.ended = none)
    (live : m.liveAt o = true) : HolderOrder.Lasting m o i := by
  obtain ⟨ls, held, layers⟩ := sup
  have covers : Covers c env V den bounds m i ls := by
    obtain ⟨low, e, hi, use, _⟩ := lead
    exact covers_of on layers low hi use
  obtain ⟨ms, p, a, run, last, lt, first, next⟩ := CallProof.path_through on.before on.step on.after
  subst last
  subst first
  subst next
  obtain ⟨l, mem, obj⟩ := held.path.chain.last
  subst obj
  rcases held.cut run g shorter lead on.step covers (Nat.le_of_lt lt) (Nat.le_refl _) runs l mem live with
    ⟨_, here⟩ | ⟨_, kept⟩
  · exact .inl ⟨_, here⟩
  · exact kept.lasting

/-- What the rows of an execution supply for each use a step makes: it is kept
at the end of the step, as after a read of a handle, or a route supports it. -/
def Reached (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (bounds : MemberSite P → Frame P → List Place → Prop) (n : Machine P) : Prop :=
  ∀ (m₀ m₁ : Machine P) (s : StepSource) (o : ObjId) (i : Nat), StepOn c env n m₀ m₁ s →
    (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) → LeadingUse m₀ m₁ i →
    (m₁.ended = none → m₁.liveAt o = true → HolderOrder.Kept c env m₁ o i) ∨
      Supported c env V den bounds n m₀ s.concerns o

theorem Reached.back (all : Reached c env V den bounds n) (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) : Reached c env V den bounds m :=
  fun m₀ m₁ s o i on used lead =>
    (all m₀ m₁ s o i ⟨on.before, on.step, Lineage.append on.after path⟩ used lead).imp_right
      fun sup => sup.back reach path

/-- Every use lasts. The end of a borrowed container is on a shorter trace,
where the same holds of direct and of borrowed uses. -/
theorem uses_last (all : ∀ b : Machine P, HolderOrder.Good c env J V den b → Reached c env V den bounds b) :
    ∀ (N : Nat) (m : Machine P), HolderOrder.Good c env J V den m → m.trace.size < N → m.ended = none →
      HolderOrder.UsesLast c env m := by
  intro N
  induction N with
  | zero => exact fun _ _ less => absurd less (Nat.not_lt_zero _)
  | succ N ih =>
    intro m g less runs o live m₀ m₁ s i on used lead
    have shorter : HolderOrder.Shorter (P := P) c env J V den m.trace.size :=
      fun b gb short => ih b gb (by omega)
    rcases all m g m₀ m₁ s o i on used lead with now | sup
    · obtain ⟨u, mem, uses⟩ := used
      obtain ⟨j, low, hj⟩ := step_index mem
      have T := (g.back (on.before.tail on.step) on.after).turn on.before on.step
      exact (HolderOrder.kept_after g shorter on (HolderOrder.there_after T low hj uses) lead now runs live).lasting
    · exact sup.lasting g shorter on lead runs live

/-! ## What the reads of a step select -/

/-- A handle a frame selects by a read of the step, where the frame can also
keep a frozen value by a borrow. The last link is always a read, so a share or
the start of a statement still has the read of the handle it uses. Only the
container that the read is under can come from a borrow. -/
inductive Selects (kept : ObjId → Prop) (s : Store) (st : Strand P) (f : Frame P)
    (source : Place → Prop) : ObjId → Prop where
  | selected {p h x} : source p → LocalTo [s] f.act st.reach.redirect p → s.get? p = some h →
      x ∈ h.handleList → ((∃ a n, p.root = .binding a n) ∨
        ∃ t, p.root = .state t ∧ t ∈ st.reach.holding) → Selects kept s st f source x
  | frozen {t p h x} : Selects kept s st f source t → source p → p.root = .frozen t →
      s.get? p = some h → x ∈ h.handleList → Selects kept s st f source x
  | field {t p h x} : kept t → source p → p.root = .frozen t →
      s.get? p = some h → x ∈ h.handleList → Selects kept s st f source x

/-- A selection by reads alone is one, whatever the frame keeps. -/
theorem Selects.direct {kept : ObjId → Prop} {s : Store} {st : Strand P} {f : Frame P}
    {source : Place → Prop} (sel : SelectsHandle s st f source o) : Selects kept s st f source o := by
  induction sel with
  | selected from_ loc get has root => exact .selected from_ loc get has root
  | frozen _ from_ root get has ih => exact .frozen ih from_ root get has

/-- The creation of an object that a route supports happens before each use of
the step. No read of the step is an input. -/
theorem Supported.created (sup : Supported c env V den bounds n m src.concerns o)
    (t : Turn c env J V den m n src) (new : m.trace.size ≤ j) (hj : n.trace[j]? = some e)
    (use : e.kind.isUse = true)
    (quiet : ∀ r x, m.trace.size ≤ r → r < j → n.trace[r]? = some x → ∀ v, x.kind ≠ .atomicEnd v)
    (hi : m.trace[i]? = some d) (made : d.kind = .create o) : HappensBefore n.trace i j := by
  obtain ⟨ls, held, layers⟩ := sup
  have on : StepOn c env n m n src := ⟨t.reach, t.step, .refl _⟩
  exact held.path.chain.created t new hj use quiet held.path.links held.holding held.origin
    (covers_of on layers new hj use) i d hi made

/-- The creation of a selected object happens before each later use of the
step, by the reads or, under a container the frame keeps, by its route. -/
theorem Selects.created {st : Strand P} {f : Frame P} {source : Place → Prop}
    (sel : Selects (Supported c env V den bounds n m src.concerns) m.store st f source o)
    (t : Turn c env J V den m n src)
    (seen : ∀ p, source p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ l < j ∧ n.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (links : ∀ p u, source p → p.root = .frozen u → m.liveAt u = true)
    (new : m.trace.size ≤ j) (hj : n.trace[j]? = some e) (use : e.kind.isUse = true)
    (quiet : ∀ r x, m.trace.size ≤ r → r < j → n.trace[r]? = some x → ∀ v, x.kind ≠ .atomicEnd v) :
    m.liveAt o = true → ∀ (i : Nat) (d : Event), m.trace[i]? = some d → d.kind = .create o →
      HappensBefore n.trace i j := by
  have g : HolderOrder.Good c env J V den m :=
    ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩
  -- A handle in a frozen value was placed at the creation of the value.
  have inner {u x : ObjId} {p : Place} {h : Held} (root : p.root = .frozen u) (get : m.store.get? p = some h)
      (has : x ∈ h.handleList) (live : m.liveAt x = true) {i : Nat} {d : Event}
      (hi : m.trace[i]? = some d) (made : d.kind = .create x)
      (outer : ∀ k b, m.trace[k]? = some b → b.kind = .create u → HappensBefore n.trace k j) :
      HappensBefore n.trace i j := by
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · exact early t old hi new hj
    obtain ⟨q, cov, held⟩ := handle_place get has
    have w := HolderOrder.creations_settled g t.running live first hi made held
    have r : q.root = .frozen u := (covers_root cov).trans root
    simp only [SettledFor, r] at w
    obtain ⟨k, b, hk, container, before⟩ := w
    exact (before.longer t.pre).to (outer k b hk container)
  induction sel with
  | @selected p h o from_ _ get has root =>
    intro live i d hi made
    rcases Nat.lt_or_ge i (Machine.start c : Machine P).trace.size with old | first
    · exact early t old hi new hj
    obtain ⟨q, cov, held⟩ := handle_place get has
    obtain ⟨l, x, low, less, hl, kl⟩ := seen p from_
    have eq := covers_root cov
    have changeable : Changeable q := by
      rcases root with ⟨act, name, r⟩ | ⟨s, r, _⟩
      · exact .inl ⟨act, name, eq.trans r⟩
      · exact .inr ⟨s, eq.trans r⟩
    exact hb_trans (settled_then statementUsesOrdered t changeable
        (HolderOrder.creations_settled g t.running live first hi made held) low hl kl
        (by simp [Place.overlaps, cov]))
      (own_before t low hl (use_of_access kl) hj use less)
  | @frozen u p h o _ from_ root get has ih =>
    exact fun live i d hi made => inner root get has live hi made (ih (links p u from_ root))
  | @field u p h o here _ root get has =>
    exact fun live i d hi made => inner root get has live hi made
      fun _ _ hk container => here.created t new hj use quiet hk container

/-- A step that selects a handle read a holder of it, and each leading use of
the step is seen there, whichever way the frame reached a container. -/
theorem Selects.seen {kept : ObjId → Prop} {st : Strand P} {f : Frame P} {source : Place → Prop}
    (sel : Selects kept m.store st f source o) (t : Turn c env J V den m n src)
    (seen : ∀ p, source p → ∃ (l : Nat) (d : Event), m.trace.size ≤ l ∧ n.trace[l]? = some d ∧
      d.kind = .access { kind := .read, place := p })
    (links : ∀ p u, source p → p.root = .frozen u → m.liveAt u = true) :
    ∃ h, m.heldAt o h = true ∧ HolderOrder.Plain h ∧
      ∀ i, LeadingUse m n i → HolderOrder.Seen c env n o i h := by
  cases sel with
  | selected from_ loc get has root =>
    exact HolderOrder.selected_seen t (.selected from_ loc get has root) seen links
  | frozen _ from_ root get has | field _ from_ root get has =>
    exact HolderOrder.field_seen t root (seen _ from_) (links _ _ from_ root) get has

end Kernel.FrozenBorrow.Order
