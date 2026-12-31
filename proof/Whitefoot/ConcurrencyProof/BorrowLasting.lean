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
  {d e : Event} {o : ObjId}

/-- The layers of the route are those of each use its step makes. -/
theorem covers_of {ls : List Link} (on : StepOn c env n m₀ m₁ src)
    (layers : ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      Layers c env V den n (m₀.originOf src.concerns) l.place)
    (low : m₀.trace.size ≤ i) (hi : m₁.trace[i]? = some e) (use : e.kind.isUse = true) :
    Covers c env V den n i ls := by
  intro l mem base d hd
  cases Option.some.inj (hd.symm.trans (at_longer (StepOn.pre on) hi))
  rw [(own_use on.step low hi use).2]
  exact layers l mem base

/-- A use through a kept route lasts to every later running machine where its
object lives. -/
theorem Supported.lasting (sup : Supported c env V den m m₀ src.concerns o)
    (g : HolderOrder.Good c env J V den m) (shorter : HolderOrder.Shorter (P := P) c env J V den m.trace.size)
    (on : StepOn c env m m₀ m₁ src) (lead : LeadingUse m₀ m₁ i) (runs : m.ended = none)
    (live : m.liveAt o = true) : HolderOrder.Lasting m o i := by
  obtain ⟨ls, held, layers⟩ := sup
  have covers : Covers c env V den m i ls := by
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
    (n : Machine P) : Prop :=
  ∀ (m₀ m₁ : Machine P) (s : StepSource) (o : ObjId) (i : Nat), StepOn c env n m₀ m₁ s →
    (∃ e ∈ stepEvents m₀ m₁, e.kind.usesObject o = true) → LeadingUse m₀ m₁ i →
    (m₁.ended = none → m₁.liveAt o = true → HolderOrder.Kept c env m₁ o i) ∨
      Supported c env V den n m₀ s.concerns o

theorem Reached.back (all : Reached c env V den n) (reach : Reaches c env (Machine.start c) m)
    (path : Reaches c env m n) : Reached c env V den m :=
  fun m₀ m₁ s o i on used lead =>
    (all m₀ m₁ s o i ⟨on.before, on.step, Lineage.append on.after path⟩ used lead).imp_right
      fun sup => MemberRestriction.supportedBack sup ⟨reach, path⟩

/-- Every use lasts. The end of a borrowed container is on a shorter trace,
where the same holds of direct and of borrowed uses. -/
theorem uses_last (all : ∀ b : Machine P, HolderOrder.Good c env J V den b → Reached c env V den b) :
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

/-- The creation of an object that a route supports happens before each use of
the step. No read of the step is an input. -/
theorem Supported.created {a : Access} (sup : Supported c env V den n m src.concerns o)
    (t : Turn c env J V den m n src) (new : m.trace.size ≤ j) (hj : n.trace[j]? = some e)
    (kind : e.kind = .access a)
    (hi : m.trace[i]? = some d) (made : d.kind = .create o) : HappensBefore n.trace i j := by
  obtain ⟨ls, held, layers⟩ := sup
  have on : StepOn c env n m n src := ⟨t.reach, t.step, .refl _⟩
  exact held.created t new hj kind (covers_of on layers new hj (use_of_access kind)) hi made

/-- The rows of an execution supply every use it made: a step kept the use
after a read of a handle, or its strand has a route with layers. -/
theorem reached (g : HolderOrder.Good c env J V den n) : Reached c env V den n := by
  intro m₀ m₁ s o i on ⟨e, mem, uses⟩ lead
  have T := (g.back (on.before.tail on.step) on.after).turn on.before on.step
  obtain ⟨j, low, hj⟩ := step_index mem
  have rows := MemberRestriction.rowsKeptBy on.after g.faithful.layered
  by_cases now : m₁.ended = none ∧ m₁.liveAt o = true
  · rcases HolderOrder.first_kept T rows now.1 now.2 low hj uses lead with kept | sup
    · exact .inl fun _ _ => kept
    · exact .inr sup
  · exact .inl fun runs live => absurd ⟨runs, live⟩ now

/-- Every leading use of a live object has a holder left after it, or comes
before the end of a handle. -/
theorem usesLast (g : HolderOrder.Good c env J V den m) (runs : m.ended = none) : HolderOrder.UsesLast c env m :=
  uses_last (fun _ => reached) _ m g (Nat.lt_succ_self _) runs

end Kernel.FrozenBorrow.Order
