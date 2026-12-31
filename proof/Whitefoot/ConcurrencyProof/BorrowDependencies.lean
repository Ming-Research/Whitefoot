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
    ((ov_covers_iff.mp under).1.symm.trans loan.root) there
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

#print axioms LoanLayered.each

end Kernel.FrozenBorrow.Order
