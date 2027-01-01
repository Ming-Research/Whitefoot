module

public import Whitefoot.ConcurrencyProof.BorrowLasting
public import Whitefoot.ConcurrencyProof.BorrowLoan

/-! # Every frozen place a reference rests on [EXEC-4, SHARE-1, PRE-1]

An access through a reference reads one place, but the reference can rest on
more frozen objects: its other targets, the base of its range and the key sets
that selected its place. Each is kept by a route of its own. One access orders
the first take on every one of these routes, each by that route's handles and
layers and none by those of the place it read.
-/

@[expose] public section


namespace Kernel.FrozenBorrow.Order

open HandleOrder HandlePlaces

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {m n : Machine P} {i j : Nat} {e d : Event} {o : ObjId}

/-- A given route keeps `o` for the strand at `m`, and its ordinary holders
have their layers at the horizon `n`. -/
def Layered (c : C) (env : Env) (V : Views Q) (den : Denotes Q) (n m : Machine P)
    (actor : StrandId) (ls : List Link) (o : ObjId) : Prop :=
  Retaining m actor ls o ∧
    ∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      Layers c env V den n (m.originOf actor) l.place

/-- The routes of a loan at one use: that of the place read, and that of each
other place the reference rests on. -/
structure LoanLayered (c : C) (env : Env) (V : Views Q) (den : Denotes Q) (n m : Machine P)
    (actor : StrandId) (b : Loan) (o : ObjId) : Prop where
  root : b.selected.root = .frozen o
  selected : Layered c env V den n m actor b.links o
  others : ∀ d ∈ b.others, ∀ u, d.place.root = .frozen u → Layered c env V den n m actor d.links u

/-- The use `i` of turn `a` comes before the first take of each handle of the
route up to turn `n`, and before the end of the life of `o` in the turn that
follows. -/
structure TakenAfter (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (ms : Nat → Machine P) (a n i : Nat) (ls : List Link) (o : ObjId) : Prop where
  holders : ∀ k, a ≤ k → k ≤ n → (ms k).ended = none → ∀ l ∈ ls, (ms k).liveAt l.obj = true →
    (HolderOrder.Untaken ms a k l.obj l.place ∧ (ms k).heldAt l.obj (.place l.place) = true) ∨
      (a < k ∧ HolderOrder.Kept c env (ms k) l.obj i)
  life : ∀ (v : Machine P) (last : StepSource) (q : Nat) (d : Event) (b : Bool), a < n →
    Turn c env J V den (ms n) v last → (ms n).trace.size ≤ q → v.trace[q]? = some d →
    d.kind = .endOfLife o b → HappensBefore v.trace i q

/-- One route, for any leading use of the turn. The use need not read the
object the route keeps. -/
theorem Layered.takenAfter {ms : Nat → Machine P} {a n : Nat} {ls : List Link} {src : StepSource}
    (route : Layered c env V den (ms n) (ms a) src.concerns ls o) (run : RunTo c env ms n)
    (g : HolderOrder.Good c env J V den (ms n)) (before : a < n) (lead : LeadingUse (ms a) (ms (a + 1)) i)
    (move : stepAt c env (ms a) src = some (ms (a + 1))) :
    TakenAfter c env J V den ms a n i ls o := by
  have shorter : HolderOrder.Shorter (P := P) c env J V den (ms n).trace.size :=
    fun _ good _ runs => usesLast good runs
  have on : StepOn c env (ms n) (ms a) (ms (a + 1)) src :=
    ⟨run.started (Nat.le_of_lt before), move, run.reaches before (Nat.le_refl _)⟩
  have covers : Covers c env V den (ms n) i ls := by
    obtain ⟨low, _, hi, use, _⟩ := lead
    exact covers_of on route.2 low hi use
  exact {
    holders := fun k after le running => route.1.cut run g shorter lead move covers after le running
    life := fun _ _ _ _ _ later t low seen ends =>
      route.1.life run later shorter lead move covers t low seen ends }

/-- An access under a frozen object that exists before the turn leads its
turn. -/
theorem access_leads {src : StepSource} {w : Access} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (low : m.trace.size ≤ j) (hj : n.trace[j]? = some e)
    (kind : e.kind = .access w) (root : w.place.root = .frozen o) (there : m.liveAt o = true) :
    LeadingUse m n j := by
  rcases leading_cases reach step low hj (by rw [kind]; exact access_uses (.inl root)) with
    lead | ends | ends | ⟨l, d, _, low', hl, made⟩
  · exact lead
  · rw [kind] at ends
    cases ends
  · rw [kind] at ends
    cases ends
  · obtain ⟨_, obj, _⟩ := there_of_live there
    rw [(create_born reach step low' hl made).1] at obj
    cases obj

/-- One access through a loan comes before the first take on each of its
routes: that of the place read and that of every other place the reference
rests on, each by its own handles and layers. -/
theorem LoanLayered.takenAfter {ms : Nat → Machine P} {a n : Nat} {b : Loan} {src : StepSource} {w : Access}
    (loan : LoanLayered c env V den (ms n) (ms a) src.concerns b o) (run : RunTo c env ms n)
    (g : HolderOrder.Good c env J V den (ms n)) (before : a < n)
    (move : stepAt c env (ms a) src = some (ms (a + 1)))
    (low : (ms a).trace.size ≤ j) (hj : (ms (a + 1)).trace[j]? = some e) (kind : e.kind = .access w)
    (under : b.selected.covers w.place = true) :
    TakenAfter c env J V den ms a n j b.links o ∧
      ∀ d ∈ b.others, ∀ u, d.place.root = .frozen u → TakenAfter c env J V den ms a n j d.links u := by
  obtain ⟨l, mem, last⟩ := loan.selected.1.path.chain.last
  have there : (ms a).liveAt o = true := last ▸ (loan.selected.1.path.links l mem).2
  have lead := access_leads (run.started (Nat.le_of_lt before)) move low hj kind
    ((ov_covers_iff.mp under).1.trans loan.root) there
  exact ⟨loan.selected.takenAfter run g before lead move,
    fun d hd u root => (loan.others d hd u root).takenAfter run g before lead move⟩

/-- The two parts are all of it: each frozen place the reference's value names,
as a target or in its support, has a route the access comes before the takes
of. -/
theorem LoanLayered.each {ms : Nat → Machine P} {a n : Nat} {b : Loan} {src : StepSource} {w : Access}
    (loan : LoanLayered c env V den (ms n) (ms a) src.concerns b o) (complete : b.complete)
    (run : RunTo c env ms n) (g : HolderOrder.Good c env J V den (ms n)) (before : a < n)
    (move : stepAt c env (ms a) src = some (ms (a + 1)))
    (low : (ms a).trace.size ≤ j) (hj : (ms (a + 1)).trace[j]? = some e) (kind : e.kind = .access w)
    (under : b.selected.covers w.place = true) {p : Place} (mem : p ∈ b.parts) :
    ∃ u ls, p.root = .frozen u ∧ Retaining (ms a) src.concerns ls u ∧
      TakenAfter c env J V den ms a n j ls u := by
  obtain ⟨u, root⟩ : ∃ u, p.root = .frozen u := by
    have only := (List.mem_filter.mp mem).2
    cases r : p.root with
    | frozen u => exact ⟨u, rfl⟩
    | _ => rw [r] at only; cases only
  obtain ⟨one, rest⟩ := loan.takenAfter run g before move low hj kind under
  obtain ⟨q, at_⟩ := List.getElem?_of_mem mem
  by_cases same : q = b.index
  · subst same
    obtain rfl : p = b.selected := Option.some.inj (at_.symm.trans complete.1)
    cases Root.frozen.inj (root.symm.trans loan.root)
    exact ⟨_, b.links, root, loan.selected.1, one⟩
  · have other : p ∈ b.others.map (·.place) := by
      rw [complete.2]
      exact List.mem_eraseIdx_iff_getElem?.mpr ⟨q, same, at_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp other
    exact ⟨u, d.links, root, (loan.others d hd u root).1, rest d hd u root⟩

section First

open HolderOrder

variable {ms : Nat → Machine P} {a N : Nat} {ls : List Link} {src : StepSource}

/-- The original place stays occupied through the cut, or its first take
is at a specific step on this path. Comes compares turns, allowing the
leading use itself in a turn that takes the handle. -/
def FirstTake (c : C) (env : Env) (ms : Nat → Machine P) (a N i : Nat) (l : Link) : Prop :=
  (Untaken ms a N l.obj l.place ∧ (ms N).heldAt l.obj (.place l.place) = true) ∨
    ∃ k, a ≤ k ∧ k < N ∧ Untaken ms a k l.obj l.place ∧ (ms k).heldAt l.obj (.place l.place) = true ∧
      ∃ s, stepAt c env (ms k) s = some (ms (k+1)) ∧
        (ms k).takes (ms (k+1)) s l.obj (.place l.place) = true ∧ Comes (ms k) (ms (k+1)) i

/-- A first take inside a frozen container follows its end. The end can
itself be in the last step, whose result need not be race free. -/
private theorem compareLinks (chain : Chain ls o) (run : RunTo c env ms N)
    (turns : Turns c env J V den ms N) (lead : LeadingUse (ms a) (ms (a+1)) i)
    (links : ∀ l ∈ ls, l.atStore (ms a).store ∧ (ms a).liveAt l.obj = true)
    (clear : ¬ BaseTake c env ms a N i ls) :
    ∀ l ∈ ls, ∀ k < N, ∀ s, LaterTake c env ms a k l.obj l.place s → Comes (ms k) (ms (k+1)) i := by
  induction chain with
  | first l base =>
    intro x mem k lt s take
    have eq : x = l := List.mem_singleton.mp mem
    subst x
    exact Classical.byContradiction fun bad => clear ⟨l, List.mem_cons_self, base, k, lt, s, take, bad⟩
  | @inner tail u l outer root ih =>
    have kept : ∀ x ∈ tail, x.atStore (ms a).store ∧ (ms a).liveAt x.obj = true :=
      fun x hx => links x (List.mem_cons_of_mem _ hx)
    have outside : ¬ BaseTake c env ms a N i tail :=
      fun ⟨x, mem, rest⟩ => clear ⟨x, List.mem_cons_of_mem _ mem, rest⟩
    intro x mem k lt s take
    rcases List.mem_cons.mp mem with eq | hx
    · subst x
      apply Classical.byContradiction
      intro bad
      obtain ⟨y, hy, obj⟩ := outer.last
      have alive : (ms a).liveAt u = true := obj ▸ (kept y hy).2
      obtain ⟨r, after, rn, q, d, flag, low, seen, ends, unordered⟩ :=
        containerEnd run turns lead root alive lt take bad
      obtain ⟨source, step⟩ := run.2 r rn
      have shorter : Shorter (P := P) c env J V den (ms r).trace.size :=
        fun _ good _ runs => usesLast good runs
      rcases outer.life (run.before (Nat.le_of_lt rn)) shorter lead after kept
          (turns r rn source step) low seen ends with hb | ⟨z, hz, base, j, jr, rest⟩
      · exact unordered hb
      · exact outside ⟨z, hz, base, j, Nat.lt_trans jr rn, rest⟩
    · exact ih kept outside x hx k lt s take

theorem Layered.firstTake (route : Layered c env V den (ms N) (ms a) src.concerns ls o)
    (run : RunTo c env ms N) (turns : Turns c env J V den ms N) (before : a < N)
    (lead : LeadingUse (ms a) (ms (a+1)) i) (move : stepAt c env (ms a) src = some (ms (a+1))) :
    ∀ l ∈ ls, FirstTake c env ms a N i l := by
  have on : StepOn c env (ms N) (ms a) (ms (a+1)) src :=
    ⟨run.started (Nat.le_of_lt before), move, run.reaches before (Nat.le_refl _)⟩
  have covers : Covers c env V den (ms N) i ls := by
    obtain ⟨low, _, hi, use, _⟩ := lead
    exact covers_of on route.2 low hi use
  have clear := route.1.clearTurns run turns lead move covers
  intro l mem
  have order := compareLinks route.1.path.chain run turns lead route.1.path.links clear l mem
  suffices all : ∀ k, a ≤ k → k ≤ N → FirstTake c env ms a k i l from
    all N (Nat.le_of_lt before) (Nat.le_refl _)
  intro k le
  induction le with
  | refl =>
    intro _
    have found := (route.1.path.links l mem).1
    unfold Link.atStore at found
    exact .inl ⟨fun _ lo hi => absurd hi (Nat.not_lt_of_ge lo), decide_eq_true found⟩
  | @step k le ih =>
    intro bound
    rcases ih (Nat.le_of_lt bound) with ⟨untaken, here⟩ | ⟨j, aj, jk, rest⟩
    · obtain ⟨s, step⟩ := run.2 k bound
      cases take : (ms k).takes (ms (k+1)) s l.obj (.place l.place) with
      | false =>
        have next := (HandleSteps.holders_lose (run.started (Nat.le_of_lt bound)) step (.place l.place) here).resolve_right
          (by rw [take]; exact Bool.false_ne_true)
        refine .inl ⟨?_, next⟩
        intro j lo hi actor
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
        · exact take
        · exact untaken j lo lt actor
      | true =>
        refine .inr ⟨k, le, Nat.lt_succ_self _, untaken, here, s, step, take, ?_⟩
        rcases Nat.eq_or_lt_of_le le with eq | later
        · subst k
          exact .inl ⟨i, lead, .inl rfl⟩
        · exact order k bound s ⟨later, untaken, here, step, take⟩
    · exact .inr ⟨j, aj, Nat.lt_succ_of_lt jk, rest⟩

/-- The selected occurrence and every other frozen occurrence of a complete
loan use the same access index, even on the last step of the run. -/
theorem LoanLayered.firstTakes {b : Loan} {w : Access}
    (loan : LoanLayered c env V den (ms N) (ms a) src.concerns b o) (complete : b.complete)
    (run : RunTo c env ms N) (turns : Turns c env J V den ms N) (before : a < N)
    (move : stepAt c env (ms a) src = some (ms (a+1)))
    (low : (ms a).trace.size ≤ j) (hj : (ms (a+1)).trace[j]? = some e) (kind : e.kind = .access w)
    (under : b.selected.covers w.place = true) :
    b.parts[b.index]? = some b.selected ∧ b.others.map (·.place) = b.parts.eraseIdx b.index ∧
    (∀ l ∈ b.links, FirstTake c env ms a N j l) ∧
    ∀ d ∈ b.others, ∀ l ∈ d.links, FirstTake c env ms a N j l := by
  obtain ⟨l, mem, last⟩ := loan.selected.1.path.chain.last
  have there : (ms a).liveAt o = true := last ▸ (loan.selected.1.path.links l mem).2
  have lead := access_leads (run.started (Nat.le_of_lt before)) move low hj kind
    ((ov_covers_iff.mp under).1.trans loan.root) there
  refine ⟨complete.1, complete.2, loan.selected.firstTake run turns before lead move, ?_⟩
  intro d hd
  have part : d.place ∈ b.parts := by
    have mem := List.mem_map_of_mem (f := fun x : Dependency => x.place) hd
    rw [complete.2] at mem
    exact List.mem_of_mem_eraseIdx mem
  obtain ⟨u, root⟩ : ∃ u, d.place.root = .frozen u := by
    have only := (List.mem_filter.mp part).2
    cases r : d.place.root with
    | frozen u => exact ⟨u, rfl⟩
    | _ => rw [r] at only; cases only
  exact (loan.others d hd u root).firstTake run turns before lead move

end First

#print axioms LoanLayered.firstTakes
#print axioms LoanLayered.each

end Kernel.FrozenBorrow.Order
