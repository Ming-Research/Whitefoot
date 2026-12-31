module

public import Whitefoot.ConcurrencyProof.BorrowTake

/-! # Following cleanup through a frozen borrow [EXEC-2, EXEC-4]

A cleanup takes a handle inside a frozen value only after ending the
container. Follow the same leading use back through the containing
objects, without requiring a use event for any of those objects.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

open HolderOrder HandleOrder HandlePlaces
open StrandOrder (same_hb hb_trans)
open StrandTrace (inside)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {ms : Nat → Machine P} {a n i : Nat}
  {o : ObjId} {ls : List Link}

/-- Locate the turn adding a given event, retaining the numbered path
even where consecutive machines have the same trace. -/
private theorem eventTurn {q : Nat} {d : Event} (run : RunTo c env ms n)
    (low : (ms a).trace.size ≤ q) (le : a ≤ n) (seen : (ms n).trace[q]? = some d) :
    ∃ k, a ≤ k ∧ k < n ∧ (ms k).trace.size ≤ q ∧ (ms (k+1)).trace[q]? = some d := by
  induction le with
  | refl => exact absurd (inside seen) (Nat.not_lt_of_ge low)
  | @step k le ih =>
    by_cases early : q < (ms k).trace.size
    · have pre := prefix_of_reaches (run.started (Nat.le_succ k))
        (run.reaches (Nat.le_succ k) (Nat.le_refl _))
      obtain ⟨j, aj, jk, rest⟩ := ih (run.before (Nat.le_succ k))
        ((getElem?_of_prefix pre early).symm.trans seen)
      exact ⟨j, aj, Nat.lt_succ_of_lt jk, rest⟩
    · exact ⟨k, le, Nat.lt_succ_self _, Nat.le_of_not_lt early, seen⟩

/-- A comparison left at an ordinary holder. The list is the route
chosen at formation, with an independent application for each support. -/
def BaseTake (c : C) (env : Env) (ms : Nat → Machine P) (a n i : Nat) (ls : List Link) : Prop :=
  ∃ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) ∧
    ∃ j < n, ∃ s, LaterTake c env ms a j l.obj l.place s ∧ ¬ Comes (ms j) (ms (j+1)) i

private theorem containerEnd {j : Nat} {s : StepSource} {l : Link}
    (run : RunTo c env ms n) (g : HolderOrder.Good c env J V den (ms n))
    (lead : LeadingUse (ms a) (ms (a+1)) i)
    (root : l.place.root = .frozen o) (live : (ms a).liveAt o = true)
    (lt : j < n) (take : LaterTake c env ms a j l.obj l.place s)
    (bad : ¬ Comes (ms j) (ms (j+1)) i) :
    ∃ k, a < k ∧ k < n ∧ ∃ q d b, (ms k).trace.size ≤ q ∧
      (ms (k+1)).trace[q]? = some d ∧ d.kind = .endOfLife o b ∧
      ¬ HappensBefore (ms (k+1)).trace i q := by
  have jn := Nat.le_of_lt lt
  have aj := take.later
  have an : a < n := Nat.le_trans aj jn
  have t := (g.back (run.started lt) (run.reaches lt (Nat.le_refl _))).turn
    (run.started jn) take.step
  obtain ⟨_, _, _, ⟨r, e, w, low, hr, kind, writes, covers, unordered⟩ |
    ⟨z, x, _, binding, _⟩⟩ := take.classify run g lt lead bad
  · obtain ⟨q, d, less, hq, strand, ⟨fresh, made⟩ | ⟨⟨b, ends⟩, _⟩⟩ :=
      frozen_access t low hr kind writes ((covers_root covers).symm.trans root)
    · obtain ⟨ob, get, _⟩ := there_of_live live
      have there := stays (run.started (Nat.le_of_lt an)) (run.reaches (Nat.le_of_lt aj) jn)
        (show (ms a).obj? o ≠ none by rw [get]; exact nofun)
      exact absurd (create_new t.reach t.step fresh hq made).1 there
    have actor := (own_use take.step low hr (use_of_access kind)).1
    have sub := run.before lt
    have start := run.started (Nat.le_of_lt an)
    have aq : (ms a).trace.size ≤ q := by
      apply Nat.le_of_not_lt
      intro old
      have pre := prefix_of_reaches start (sub.reaches (show a ≤ j + 1 by omega) (Nat.le_refl _))
      exact unended_live start live q d b ((getElem?_of_prefix pre old).symm.trans hq) ends
    obtain ⟨k, ak, kj, fresh, seen⟩ := eventTurn sub aq (by omega) hq
    rcases Nat.eq_or_lt_of_le ak with eq | after
    · subst k
      obtain ⟨source, step⟩ := run.2 a an
      obtain ⟨li, f, hi, used, _⟩ := lead
      have same := (own_use step li hi used).1.trans
        ((own_use step fresh seen (by rw [ends]; rfl)).1.symm.trans (strand.trans actor.symm))
      have pre := prefix_of_reaches (run.started an) (run.reaches aj jn)
      exact absurd (same_hb (Nat.lt_of_lt_of_le (inside (at_longer pre hi)) low)
        (at_longer t.pre (at_longer pre hi)) hr same) unordered
    · refine ⟨k, after, Nat.lt_of_lt_of_le kj lt, q, d, b, fresh, seen, ends, fun hb => ?_⟩
      have pre := prefix_of_reaches (sub.started kj) (sub.reaches kj (Nat.le_refl _))
      exact unordered (hb_trans (before_longer pre hb) (same_hb less hq hr (strand.trans actor.symm)))
  · rw [root] at binding
    cases binding

/-- Resolve cleanup at every immutable link. Only the binding or
opened state at the outside of the chain needs a permission comparison. -/
theorem Chain.life (chain : Chain ls o) (run : RunTo c env ms n)
    (shorter : Shorter (P := P) c env J V den (ms n).trace.size)
    (lead : LeadingUse (ms a) (ms (a+1)) i) (before : a < n)
    (links : ∀ l ∈ ls, l.atStore (ms a).store ∧ (ms a).liveAt l.obj = true)
    {v : Machine P} {src : StepSource} (t : Turn c env J V den (ms n) v src)
    {q : Nat} {d : Event} {b : Bool} (low : (ms n).trace.size ≤ q)
    (seen : v.trace[q]? = some d) (ends : d.kind = .endOfLife o b) :
    HappensBefore v.trace i q ∨ BaseTake c env ms a n i ls := by
  induction chain generalizing n v src q d b with
  | first l base =>
    obtain ⟨found, live⟩ := links l List.mem_cons_self
    unfold Link.atStore at found
    have plain : Plain (.place l.place) := by
      apply plain_place
      intro u
      rcases base with ⟨act, x, h⟩ | ⟨z, h⟩ <;> rw [h] <;> exact nofun
    exact (borrow_life run shorter t lead before live (decide_eq_true found) plain low seen ends).imp_right
      fun bad => ⟨l, List.mem_cons_self, base, bad⟩
  | @inner tail u l outer root ih =>
    obtain ⟨found, live⟩ := links l List.mem_cons_self
    unfold Link.atStore at found
    have plain : Plain (.place l.place) := plain_place fun _ => by rw [root]; exact nofun
    rcases borrow_life run shorter t lead before live (decide_eq_true found) plain low seen ends with
      ordered | ⟨j, lt, s, take, bad⟩
    · exact .inl ordered
    have g : HolderOrder.Good c env J V den (ms n) :=
      ⟨t.sound, t.permitted, t.values, t.reach, t.before, t.free, t.order⟩
    have kept : ∀ x ∈ tail, x.atStore (ms a).store ∧ (ms a).liveAt x.obj = true :=
      fun x hx => links x (List.mem_cons_of_mem _ hx)
    obtain ⟨x, hx, obj⟩ := outer.last
    have alive : (ms a).liveAt u = true := obj ▸ (kept x hx).2
    obtain ⟨k, after, kn, r, e, flag, fresh, he, ended, unordered⟩ :=
      containerEnd run g lead root alive lt take bad
    obtain ⟨source, step⟩ := run.2 k kn
    have turn := (g.back (run.started kn) (run.reaches kn (Nat.le_refl _))).turn
      (run.started (Nat.le_of_lt kn)) step
    rcases ih (run.before (Nat.le_of_lt kn))
        (shorter.mono (HolderOrder.size_le (run.started (Nat.le_of_lt kn)) (run.reaches (Nat.le_of_lt kn) (Nat.le_refl _)))) after kept turn fresh he ended with
      hb | ⟨link, mem, base, j', jk, rest⟩
    · exact absurd hb unordered
    · exact .inr ⟨link, List.mem_cons_of_mem _ mem, base, j', Nat.lt_trans jk kn, rest⟩

/-- At every later running cut, each holder of the chain is still untaken and
holds its handle, or its first take has established `Kept`. The alternative is
again a take of an ordinary holder. A container that ends moves the comparison
to the strictly earlier cut of its end. -/
theorem Chain.cut (chain : Chain ls o) (run : RunTo c env ms n)
    (g : HolderOrder.Good c env J V den (ms n))
    (shorter : Shorter (P := P) c env J V den (ms n).trace.size)
    (lead : LeadingUse (ms a) (ms (a+1)) i) (before : a ≤ n)
    (links : ∀ l ∈ ls, l.atStore (ms a).store ∧ (ms a).liveAt l.obj = true)
    (running : (ms n).ended = none) :
    BaseTake c env ms a n i ls ∨ ∀ l ∈ ls, (ms n).liveAt l.obj = true →
      (Untaken ms a n l.obj l.place ∧ (ms n).heldAt l.obj (.place l.place) = true) ∨
        (a < n ∧ Kept c env (ms n) l.obj i) := by
  induction chain with
  | first l base =>
    obtain ⟨found, live⟩ := links l List.mem_cons_self
    unfold Link.atStore at found
    have plain : Plain (.place l.place) := by
      apply plain_place
      intro u
      rcases base with ⟨act, x, h⟩ | ⟨z, h⟩ <;> rw [h] <;> exact nofun
    refine Classical.or_iff_not_imp_left.mpr fun clear x mem alive => ?_
    have eq := List.mem_singleton.mp mem
    subst eq
    rcases borrow_cut run g shorter lead before live (decide_eq_true found) plain running alive with
      here | kept | take
    · exact .inl here
    · exact .inr kept
    · exact absurd ⟨_, List.mem_cons_self, base, take⟩ clear
  | @inner tail u l outer root ih =>
    obtain ⟨found, live⟩ := links l List.mem_cons_self
    unfold Link.atStore at found
    have plain : Plain (.place l.place) := plain_place fun _ => by rw [root]; exact nofun
    have kept : ∀ x ∈ tail, x.atStore (ms a).store ∧ (ms a).liveAt x.obj = true :=
      fun x hx => links x (List.mem_cons_of_mem _ hx)
    refine Classical.or_iff_not_imp_left.mpr fun clear => ?_
    have clearTail : ¬ BaseTake c env ms a n i tail :=
      fun ⟨x, mem, rest⟩ => clear ⟨x, List.mem_cons_of_mem _ mem, rest⟩
    have rest := (ih kept).resolve_left clearTail
    intro x mem alive
    rcases List.mem_cons.mp mem with eq | mem
    · subst eq
      rcases borrow_cut run g shorter lead before live (decide_eq_true found) plain running alive with
        here | kept' | ⟨j, lt, s, take, bad⟩
      · exact .inl here
      · exact .inr kept'
      · obtain ⟨y, hy, obj⟩ := outer.last
        have alive : (ms a).liveAt u = true := obj ▸ (kept y hy).2
        obtain ⟨k, after, kn, r, e, flag, fresh, he, ended, unordered⟩ :=
          containerEnd run g lead root alive lt take bad
        obtain ⟨source, step⟩ := run.2 k kn
        have turn := (g.back (run.started kn) (run.reaches kn (Nat.le_refl _))).turn
          (run.started (Nat.le_of_lt kn)) step
        rcases outer.life (run.before (Nat.le_of_lt kn))
            (shorter.mono (HolderOrder.size_le (run.started (Nat.le_of_lt kn)) (run.reaches (Nat.le_of_lt kn) (Nat.le_refl _))))
            lead after kept turn fresh he ended with
          hb | ⟨link, mem, base, j', jk, rest⟩
        · exact absurd hb unordered
        · exact absurd ⟨link, mem, base, j', Nat.lt_trans jk kn, rest⟩ clearTail
    · exact rest x mem alive

theorem Anchored.life (held : Anchored (ms a) ls o) (run : RunTo c env ms n)
    (shorter : Shorter (P := P) c env J V den (ms n).trace.size)
    (lead : LeadingUse (ms a) (ms (a+1)) i) (before : a < n)
    {v : Machine P} {src : StepSource} (t : Turn c env J V den (ms n) v src)
    {q : Nat} {d : Event} {b : Bool} (low : (ms n).trace.size ≤ q)
    (seen : v.trace[q]? = some d) (ends : d.kind = .endOfLife o b) :
    HappensBefore v.trace i q ∨ BaseTake c env ms a n i ls :=
  held.chain.life run shorter lead before held.links t low seen ends

end Kernel.FrozenBorrow
