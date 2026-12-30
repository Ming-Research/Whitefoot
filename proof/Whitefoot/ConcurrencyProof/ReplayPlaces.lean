import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.ReplayEffects

/-! # The places and the queues of the two runs a replay pairs (#1168)

The child reaches a code place through its copies' redirects, the starter
through its own. Where the code names no copy and the starter's redirects
reach no copy of the child's, the child's place stands on the starter's stack
for the starter's (`onStack_reached`). A release either strand queues for a
control is of a binding or of the state of an object the statement around the
site holds, which lives, so neither queue's filter drops it (`replayedRelease`),
and the queues a control leaves agree (`newQueue`). The starter's record
follows the child's frames and mode (`stackMove`) and returns to the record it
had on entry (`stackBack`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ReplayPlaces

variable {P : Type}

/-! ## Copies -/

theorem copyRootEq {x z : StrandId} {i j : Nat}
    (h : (copyPlace (x, 0) i).root = (copyPlace (z, 0) j).root) : x = z ∧ i = j := by
  obtain ⟨acts, names⟩ := Root.binding.inj h
  exact ⟨(Prod.mk.inj acts).1, Nat.repr_inj.mp ((String.append_right_inj copyPrefix).mp names)⟩

theorem copyOutside (z : StrandId) (i : Nat) : (copyPlace (z, 0) i).outsideCopies = false := by
  have h : (copyName i).startsWith copyPrefix = true := by
    rw [copyName, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  simp [copyPlace, Place.binding, Place.outsideCopies, h]

theorem rootsApart {p q : Place} (plain : p.outsideCopies = true) (copy : q.outsideCopies = false) :
    p.root ≠ q.root := by
  intro e
  unfold Place.outsideCopies at plain copy
  rw [e, copy] at plain
  contradiction

theorem redirectOf (st : Strand P) : st.reach.redirect = st.redirect := by
  unfold Strand.reach
  split <;> rfl

theorem mem_numbered {cells : List Cell} {x : Nat × Cell} :
    x ∈ (List.range cells.length).zip cells ↔ ∃ i, ∃ hi : i < cells.length, x = (i, cells[i]) := by
  constructor
  · intro h
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
    have bound : i < cells.length := by simpa using hi
    exact ⟨i, bound, by simpa using eq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩

/-- Each redirect a site's launch puts before the starter's sends a cell to
the child's copy of it. -/
theorem layerCells (b : MemberSite P) (z : StrandId) :
    ∀ x ∈ (((List.range b.cells.length).zip b.cells).map fun (i, cl) => (cl.places, copyPlace (z, 0) i)),
      ∃ i, ∃ hi : i < b.cells.length, x = (b.cells[i].places, copyPlace (z, 0) i) := by
  intro x hx
  obtain ⟨⟨i, cl⟩, mem, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, eq⟩ := mem_numbered.mp mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨_, hj, rfl⟩

/-! ## A code place on the two stacks -/

theorem redirectBy_hit {A B : List (CellPlaces × Place)} {p copy : Place} {c : CellPlaces}
    (h : A.find? (fun (x, _) => x.covers p) = some (c, copy)) :
    p.redirectBy (A ++ B) = ⟨copy.root, copy.path ++ (c.below p).getD []⟩ := by
  unfold Place.redirectBy
  (rw [List.find?_append, h]) <;> rfl

theorem redirectBy_miss {A B : List (CellPlaces × Place)} {p : Place}
    (h : A.find? (fun (x, _) => x.covers p) = none) : p.redirectBy (A ++ B) = p.redirectBy B := by
  unfold Place.redirectBy
  (rw [List.find?_append, h]) <;> rfl

/-- A place under the child's copy of cell `i` stands for the place whose value
it holds, as the starter reaches it. -/
theorem onStack_copy (b : MemberSite P) (z : StrandId) {i : Nat} (hi : i < b.cells.length)
    (path : Path) :
    b.onStack z ⟨(copyPlace (z, 0) i).root, path⟩ =
      (b.cells[i].places.above path).redirectBy b.starter.reach.redirect := by
  unfold MemberSite.onStack
  split
  · rename_i j cl hB
    obtain ⟨k, hk, eq⟩ := mem_numbered.mp (List.mem_of_find?_eq_some hB)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have sat := List.find?_some hB
    simp only [beq_iff_eq] at sat
    obtain ⟨_, rfl⟩ := copyRootEq sat
    rfl
  · rename_i hB
    have miss := List.find?_eq_none.mp hB (i, b.cells[i]) (mem_numbered.mpr ⟨i, hi, rfl⟩)
    simp at miss

/-- A place the starter reaches for a code place that names no copy is no
copy of the child's, so it stands for itself. -/
theorem onStack_away (b : MemberSite P) (z : StrandId) {p : Place} (plain : p.outsideCopies = true)
    (apart : ∀ x ∈ b.starter.reach.redirect, ∀ i, x.2.root ≠ (copyPlace (z, 0) i).root) :
    b.onStack z (p.redirectBy b.starter.reach.redirect) = p.redirectBy b.starter.reach.redirect := by
  have away : ∀ i, (p.redirectBy b.starter.reach.redirect).root ≠ (copyPlace (z, 0) i).root := by
    intro i
    unfold Place.redirectBy
    split
    · rename_i c copy hit
      exact apart (c, copy) (List.mem_of_find?_eq_some hit) i
    · exact rootsApart plain (copyOutside z i)
  unfold MemberSite.onStack
  split
  · rename_i j cl hB
    have sat := List.find?_some hB
    simp only [beq_iff_eq] at sat
    exact absurd sat (away j)
  · rfl

/-- The place the child reaches for a code place that names no copy stands,
on the starter's stack, for the place the starter reaches for it. -/
theorem onStack_reached (b : MemberSite P) (z : StrandId) {L : List (CellPlaces × Place)} {t s : Strand P}
    {p : Place} (plain : p.outsideCopies = true) (child : t.redirect = L ++ b.starter.reach.redirect)
    (starter : s.redirect = b.starter.reach.redirect)
    (layer : ∀ x ∈ L, ∃ i, ∃ hi : i < b.cells.length, x = (b.cells[i].places, copyPlace (z, 0) i))
    (apart : ∀ x ∈ b.starter.reach.redirect, ∀ i, x.2.root ≠ (copyPlace (z, 0) i).root) :
    b.onStack z (t.reached p) = s.reached p := by
  have rt : t.reached p = p.redirectBy (L ++ b.starter.reach.redirect) := by
    show p.redirectBy t.reach.redirect = _
    rw [redirectOf, child]
  have rs : s.reached p = p.redirectBy b.starter.reach.redirect := by
    show p.redirectBy s.reach.redirect = _
    rw [redirectOf, starter]
  rw [rt, rs]
  cases hA : L.find? (fun (x, _) => x.covers p) with
  | some x =>
    obtain ⟨c, copy⟩ := x
    have found := List.find?_some hA
    have cov : c.covers p = true := found
    obtain ⟨i, hi, eq⟩ := layer _ (List.mem_of_find?_eq_some hA)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [redirectBy_hit hA, onStack_copy b z hi]
    obtain ⟨l, below⟩ := Option.isSome_iff_exists.mp cov
    have same : b.cells[i].places.above ((copyPlace (z, 0) i).path ++ (b.cells[i].places.below p).getD []) = p := by
      rw [below]
      exact CellPlaces.above_below below
    exact congrArg (Place.redirectBy b.starter.reach.redirect) same
  | none =>
    rw [redirectBy_miss hA]
    exact onStack_away b z plain apart

/-! ## The releases a control queues -/

theorem writesHeld {st : Strand P} {o : ObjId} (h : o ∈ st.writes) : o ∈ st.reach.holding := by
  unfold Strand.writes StrandReach.writeHolding at h
  split at h
  · cases h
  · exact List.mem_of_mem_take h

/-- A release a strand may consume, of a binding or of the state of an
object its reach holds, owes no cleanup of an older object while each such
object lives. -/
theorem replayedRelease {m : Machine P} {z : StrandId} {st : Strand P} {p : Place}
    {w : Owned → List ObjId}
    (admitted : ({ kind := .consume, place := p } : Access).admitted st.writes = true)
    (live : ∀ o ∈ st.reach.holding, ∃ ob, m.obj? o = some ob ∧ ob.live = true) :
    Pending.replayed z m (.release p w) = true := by
  simp only [Pending.replayed, Machine.cleanupObject?]
  cases hr : p.root with
  | binding a n => simp
  | constant n => simp
  | state o =>
    simp only [Access.admitted, hr, List.contains_iff_mem] at admitted
    obtain ⟨ob, hob, hl⟩ := live o (writesHeld admitted)
    simp [hob, hl]
  | frozen o => simp [Access.admitted, hr] at admitted
  | word o => simp [Access.admitted, hr] at admitted

theorem replayedDrop (z : StrandId) (m : Machine P) (a : ActId) : Pending.replayed z m (.drop a) = true :=
  rfl

theorem onStackDrop (b : MemberSite P) (z : StrandId) (a : ActId) :
    Pending.onStack b z (.drop a) = .drop a :=
  rfl

theorem onStackRelease (b : MemberSite P) (z : StrandId) (p : Place) (w : Owned → List ObjId) :
    Pending.onStack b z (.release p w) = .release (b.onStack z p) w :=
  rfl

theorem filterKeep {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) :
    (a :: l).filter p = a :: l.filter p := by
  simp [h]

theorem filterSkip {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = false) :
    (a :: l).filter p = l.filter p := by
  simp [h]

theorem releasesKept {z : StrandId} {b : MemberSite P} {u w : Machine P} {tt ss : Strand P} :
    ∀ {rel : List (Place × (Owned → List ObjId))},
      (∀ x ∈ rel, Pending.replayed z u (.release (tt.reached x.1) x.2) = true) →
      (∀ x ∈ rel, Pending.replayed z w (.release (ss.reached x.1) x.2) = true) →
      (∀ x ∈ rel, b.onStack z (tt.reached x.1) = ss.reached x.1) →
      ((rel.map fun x => (ss.reached x.1, x.2)).map (fun x => Pending.release x.1 x.2)).filter
          (Pending.replayed z w) =
        (((rel.map fun x => (tt.reached x.1, x.2)).map (fun x => Pending.release x.1 x.2)).filter
          (Pending.replayed z u)).map (Pending.onStack b z)
  | [], _, _, _ => rfl
  | x :: xs, keepU, keepW, same => by
    have rest := releasesKept (rel := xs) (fun y hy => keepU y (List.mem_cons_of_mem _ hy))
      (fun y hy => keepW y (List.mem_cons_of_mem _ hy)) (fun y hy => same y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons]
    rw [filterKeep (keepW x List.mem_cons_self), filterKeep (keepU x List.mem_cons_self), List.map_cons,
      onStackRelease, same x List.mem_cons_self, rest]

theorem dropsKept {z : StrandId} {b : MemberSite P} {u w : Machine P} :
    ∀ {drops : List ActId}, (drops.map Pending.drop).filter (Pending.replayed z w) =
      ((drops.map Pending.drop).filter (Pending.replayed z u)).map (Pending.onStack b z)
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons]
    rw [filterKeep (replayedDrop z w a), filterKeep (replayedDrop z u a), List.map_cons, onStackDrop,
      dropsKept (drops := as)]

/-- The queues a control leaves, which neither strand owed before it: the
releases it names, each kept by both filters and standing on the starter's
stack for the starter's, then the drops it owes. -/
theorem newQueue {z : StrandId} {b : MemberSite P} {u w : Machine P} {tt ss : Strand P}
    {rel : List (Place × (Owned → List ObjId))} {drops : List ActId}
    (idleS : ss.pending = []) (idleT : tt.pending = [])
    (keepU : ∀ x ∈ rel, Pending.replayed z u (.release (tt.reached x.1) x.2) = true)
    (keepW : ∀ x ∈ rel, Pending.replayed z w (.release (ss.reached x.1) x.2) = true)
    (same : ∀ x ∈ rel, b.onStack z (tt.reached x.1) = ss.reached x.1) :
    (ss.pending ++ (rel.map fun x => (ss.reached x.1, x.2)).map (fun x => Pending.release x.1 x.2) ++
        drops.map Pending.drop).filter (Pending.replayed z w) =
      ((tt.pending ++ (rel.map fun x => (tt.reached x.1, x.2)).map (fun x => Pending.release x.1 x.2) ++
        drops.map Pending.drop).filter (Pending.replayed z u)).map (Pending.onStack b z) := by
  rw [idleS, idleT, List.nil_append, List.nil_append, List.filter_append, List.filter_append,
    List.map_append, releasesKept keepU keepW same, dropsKept (u := u)]

/-! ## The controls the starter's row may end with -/

/-- The successful checked row ends with a control that names no copies. -/
theorem checkedControl {r : StrandReach} {s s' : Store} {row : Row P}
    {pre evs : List RowEvent} {ctl : Control P}
    (run : execRow r row.checkCopyNames s pre = .ok s' evs ctl) :
    ctl.outsideCopies = true := by
  induction row generalizing s pre with
  | outside => cases run
  | finish =>
    simp only [Row.checkCopyNames] at run
    split at run
    · rename_i h
      cases run
      exact h
    · cases run
  | read p k ih | consume p k _ ih | claim p _ k ih =>
    simp only [Row.checkCopyNames] at run
    split at run
    case isFalse => cases run
    simp only [execRow] at run
    repeat' first | exact ih _ run | split at run | cases run
  | write p h next ih =>
    simp only [Row.checkCopyNames] at run
    split at run
    case isFalse => cases run
    simp only [execRow] at run
    split at run
    · exact ih run
    · cases run

/-- Each place a control's effect releases is one its code names, so it
names no copy when the control names none. -/
theorem relPlain {ctl : Control P} {E : ReplayEffects.ControlEffect P} {f : Frame P} {c : Counts}
    (shape : ReplayEffects.controlEffect f c ctl = some E) (plain : ctl.outsideCopies = true) :
    ∀ x ∈ E.rel, x.1.outsideCopies = true := by
  simp only [Control.outsideCopies, Bool.and_eq_true] at plain
  have all := List.all_eq_true.mp plain.1
  cases ctl
  case tail entry args rel =>
    obtain rfl := Option.some.inj shape
    intro x hx
    exact all x.1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  case scopeExit ends rel next =>
    obtain rfl := Option.some.inj shape
    intro x hx
    exact all x.1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  case host fn args waits dest writes next =>
    cases waits
    · obtain rfl := Option.some.inj shape
      intro x hx
      simp at hx
    · cases shape
  all_goals first
    | (obtain rfl := Option.some.inj shape
       intro x hx
       simp at hx)
    | cases shape

/-! ## The starter's record -/

/-- The starter's running frame is the child's. -/
theorem insideAt {w : Machine P} {y z : StrandId} {s t : Strand P} {rest : List (Frame P)}
    {f : Frame P} {fs : List (Frame P)} (look : w.strand? y = some s)
    (frames : s.frames = t.frames ++ rest) (top : t.frames = f :: fs) (pre : z <+: f.origin) :
    z <+: w.originOf y := by
  simp only [Machine.originOf, look, Strand.origin, frames, top, List.cons_append]
  exact pre

/-- Pending changes owed outside the replayed member's subtree. The
activation receiving a change determines its owner, even for a change
to storage that the starter and the member both reach. -/
def outsideWindow (z : StrandId) (entry : ActId × List WindowExtent) : Bool :=
  !z.isPrefixOf entry.1.1

private theorem removeInside {z : StrandId} {a : ActId} (inside : z <+: a.1)
    (xs : List (ActId × List WindowExtent)) :
    (xs.filter (·.1 != a)).filter (outsideWindow z) = xs.filter (outsideWindow z) := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases same : x.1 = a
  · simp [outsideWindow, same, List.isPrefixOf_iff_prefix.mpr inside]
  · simp [bne_iff_ne.mpr same]

/-- Discharging a member's return and merging the changes into its
parent preserve every outside entry in order. At a different origin
there is no merge and the next frame need not belong to the member. -/
theorem outsideWindows_step {z : StrandId} (s : Strand P) (ctl : Control P)
    (receiver : Frame P) (rest : List (Frame P)) (b : WindowBoundary)
    (inside : z <+: b.caller.1)
    (parent : ∀ p ps, rest = p :: ps → receiver.origin = p.origin → z <+: p.act.1) :
    (windowStrand s (receiver :: rest) ctl (some b)).windows.filter (outsideWindow z) =
      s.windows.filter (outsideWindow z) := by
  let pending := if ctl.returnsWindow then s.windows.filter (·.1 != b.caller) else s.windows
  have keep : pending.filter (outsideWindow z) = s.windows.filter (outsideWindow z) := by
    unfold pending
    split
    · exact removeInside inside _
    · rfl
  cases rest with
  | nil =>
    cases ctl <;> first | rfl | exact keep
  | cons p ps =>
    by_cases stop : (receiver.origin != p.origin || b.changes.isEmpty) = true
    · cases ctl <;> first | rfl | (simp only [windowStrand, ite_eq_left stop]; exact keep)
    · have same : receiver.origin = p.origin := by
        exact Classical.byContradiction fun diff =>
          stop (Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr diff)))
      have localAct := parent p ps rfl same
      have add (ws : List WindowExtent) :
          ((p.act, ws) :: pending.filter (·.1 != p.act)).filter (outsideWindow z) =
            s.windows.filter (outsideWindow z) := by
        rw [List.filter_cons_of_neg (by simp [outsideWindow, List.isPrefixOf_iff_prefix.mpr localAct]),
          removeInside localAct, keep]
      cases ctl <;> first | rfl | (simp only [windowStrand, ite_eq_right stop]; exact add _)

private theorem windowReceiver {C : Type} [Code C P] {c : C} {before after : Store}
    {s : Strand P} {f g : Frame P} {gs : List (Frame P)} {ctl : Control P}
    {b : WindowBoundary} (recorded : windowBoundary c before after s f (g :: gs) ctl = some b) :
    f.origin = g.origin ∧ b.caller = g.act := by
  by_cases same : f.origin = g.origin
  · refine ⟨same, ?_⟩
    cases entry : windowApplication c before s f g with
    | none =>
      cases ctl <;> simp [windowBoundary, Control.returnsWindow, same, guard, entry, Option.bind_eq_some_iff] at recorded
      obtain ⟨_, _, rfl⟩ := recorded
      rfl
    | some desc =>
      obtain ⟨op, operands, direct⟩ := desc
      cases ctl <;> simp [windowBoundary, same, guard, entry] at recorded <;> subst b <;> rfl
  · cases ctl <;> simp [windowBoundary, same, guard] at recorded

/-- A pending change belongs to a frame waiting for a call of its own
origin. Adjacent in-order members do not form such a pair. -/
inductive WaitingWindow (a : ActId) : List (Frame P) → Prop
  | here {f g : Frame P} {gs : List (Frame P)} (same : f.origin = g.origin)
      (receiver : a = g.act) : WaitingWindow a (f :: g :: gs)
  | below {f : Frame P} {fs : List (Frame P)} (waiting : WaitingWindow a fs) :
      WaitingWindow a (f :: fs)

theorem WaitingWindow.pop {a : ActId} {f g : Frame P} {gs : List (Frame P)}
    (waiting : WaitingWindow a (f :: g :: gs)) (gone : f.origin = g.origin → a ≠ g.act) :
    WaitingWindow a (g :: gs) := by
  cases waiting with
  | here same receiver => exact (gone same receiver).elim
  | below tail => exact tail

theorem WaitingWindow.single {a : ActId} {f : Frame P}
    (waiting : WaitingWindow a [f]) : False := by
  cases waiting with
  | below tail => cases tail

theorem WaitingWindow.prepend {a : ActId} {fs : List (Frame P)}
    (waiting : WaitingWindow a fs) (more : List (Frame P)) :
    WaitingWindow a (more ++ fs) := by
  induction more with
  | nil => exact waiting
  | cons _ _ ih => exact .below ih

/-- A tail replacement changes the top activation but keeps its origin.
Calls and in-order launches push frames above the resumed frame. -/
theorem WaitingWindow.advance {a : ActId} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {counts : Counts} {E : ReplayEffects.ControlEffect P}
    (waiting : WaitingWindow a (f :: fs))
    (shape : ReplayEffects.controlEffect f counts ctl = some E) :
    WaitingWindow a (E.top ++ fs) := by
  have resume (h : Frame P) (eq : h.origin = f.origin) : WaitingWindow a (h :: fs) := by
    cases waiting with
    | here same key => exact .here (eq.trans same) key
    | below tail => exact .below tail
  cases ctl
  case call =>
    obtain rfl := Option.some.inj shape
    exact .below (resume _ rfl)
  case overlap members cells next =>
    obtain rfl := Option.some.inj shape
    change WaitingWindow a ((ReplayEffects.orderedFrames f.origin counts.started members ++
      [{ f with point := next }]) ++ fs)
    rw [List.append_assoc]
    exact (resume { f with point := next } rfl).prepend _
  case host fn args waits dest writes next =>
    cases waits
    · obtain rfl := Option.some.inj shape
      exact resume _ rfl
    · cases shape
  all_goals first
    | (obtain rfl := Option.some.inj shape
       exact resume _ rfl)
    | cases shape

/-- Of the non-returning controls only scope exit can add an entry.
It can do so only through two consecutive calls of the same origin. -/
private theorem effectWindowKey {C : Type} [Code C P] (c : C) (before after : Store)
    (s : Strand P) (f : Frame P) (fs : List (Frame P)) (ctl : Control P)
    {counts : Counts} {E : ReplayEffects.ControlEffect P}
    (shape : ReplayEffects.controlEffect f counts ctl = some E)
    (x : ActId × List WindowExtent)
    (mem : x ∈ (windowStrand { s with steps := s.steps + 1 } fs ctl
      (windowBoundary c before after s f fs ctl)).windows) :
    x ∈ s.windows ∨ ∃ g p ps, fs = g :: p :: ps ∧ f.origin = g.origin ∧
      g.origin = p.origin ∧ x.1 = p.act := by
  cases ctl <;> try exact .inl mem
  case ret => cases shape
  case scopeExit ends rel next =>
    cases fs with
    | nil => exact .inl mem
    | cons g gs =>
      cases h : windowBoundary c before after s f (g :: gs) (.scopeExit ends rel next) with
      | none =>
        rw [h] at mem
        exact .inl mem
      | some b =>
        rw [h] at mem
        cases gs with
        | nil => exact .inl mem
        | cons p ps =>
          by_cases stop : (g.origin != p.origin || b.changes.isEmpty) = true
          · simp only [windowStrand, ite_eq_left stop] at mem
            exact .inl mem
          · simp only [windowStrand, ite_eq_right stop, List.mem_cons] at mem
            rcases mem with rfl | old
            · have eq : g.origin = p.origin := by
                apply Classical.byContradiction
                intro diff
                exact stop (Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr diff)))
              exact .inr ⟨g, p, ps, rfl, (windowReceiver h).1, eq, rfl⟩
            · exact .inl (List.mem_filter.mp old).1

theorem waitingWindowEffect {C : Type} [Code C P] {z : StrandId} (c : C)
    (before after : Store) (s : Strand P) (f : Frame P) (fs rest : List (Frame P))
    (ctl : Control P) {counts : Counts} {E : ReplayEffects.ControlEffect P}
    (shape : ReplayEffects.controlEffect f counts ctl = some E)
    (inside : z <+: f.origin) (apart : ∀ p ∈ rest, ¬ z <+: p.origin)
    (prior : ∀ x ∈ s.windows, z <+: x.1.1 → WaitingWindow x.1 (f :: fs))
    (x : ActId × List WindowExtent)
    (mem : x ∈ (windowStrand { s with steps := s.steps + 1 } (fs ++ rest) ctl
      (windowBoundary c before after s f (fs ++ rest) ctl)).windows)
    (localKey : z <+: x.1.1) : WaitingWindow x.1 (E.top ++ fs) := by
  refine WaitingWindow.advance ?_ shape
  rcases effectWindowKey c before after s f (fs ++ rest) ctl shape x mem with
    old | ⟨g, p, ps, stack, same, joined, key⟩
  · exact prior x old localKey
  · have under : z <+: g.origin := same ▸ inside
    cases fs with
    | nil =>
      rw [List.nil_append] at stack
      exact (apart g (by rw [stack]; exact List.mem_cons_self) under).elim
    | cons h hs =>
      obtain ⟨rfl, tail⟩ := List.cons.inj stack
      cases hs with
      | nil =>
        rw [List.nil_append] at tail
        exact (apart p (by rw [tail]; exact List.mem_cons_self) (joined ▸ under)).elim
      | cons q qs =>
        have eq : q = p := (List.cons.inj tail).1
        subst p
        exact .below (.here joined key)

/-- A return within one origin removes all entries owed to the receiver.
The only possible insertion is for its own caller. This also covers a
supplied final row following an earlier operation in the same call. -/
theorem returnWindowKey {C : Type} [Code C P] (c : C) (before after : Store)
    (s : Strand P) (f g : Frame P) (gs : List (Frame P)) (results : List Owned)
    (same : f.origin = g.origin) (x : ActId × List WindowExtent)
    (mem : x ∈ (windowStrand { s with steps := s.steps + 1 } (g :: gs) (.ret results)
      (windowBoundary c before after s f (g :: gs) (.ret results))).windows) :
    (x ∈ s.windows ∧ x.1 ≠ g.act) ∨
      ∃ p ps, gs = p :: ps ∧ g.origin = p.origin ∧ x.1 = p.act := by
  cases h : windowBoundary c before after s f (g :: gs) (.ret results) with
  | none =>
    rw [h] at mem
    change x ∈ s.windows at mem
    have absent : s.windows.lookup g.act = none := by
      cases app : windowApplication c before s f g with
      | none =>
        cases prior : s.windows.lookup g.act with
        | none => rfl
        | some old => simp [windowBoundary, same, guard, app, Control.returnsWindow, prior] at h
      | some desc =>
        obtain ⟨op, operands, direct⟩ := desc
        simp [windowBoundary, same, guard, app] at h
    left
    refine ⟨mem, fun eq => ?_⟩
    have off := List.lookup_eq_none_iff.mp absent x mem
    simp [eq] at off
  | some b =>
    rw [h] at mem
    have caller := (windowReceiver h).2
    have kept (hx : x ∈ s.windows.filter (·.1 != b.caller)) :
        x ∈ s.windows ∧ x.1 ≠ g.act := by
      rw [caller] at hx
      exact ⟨(List.mem_filter.mp hx).1, bne_iff_ne.mp (List.mem_filter.mp hx).2⟩
    cases gs with
    | nil => exact .inl (kept mem)
    | cons p ps =>
      by_cases stop : (g.origin != p.origin || b.changes.isEmpty) = true
      · simp only [windowStrand, ite_eq_left stop] at mem
        exact .inl (kept mem)
      · simp only [windowStrand, ite_eq_right stop, List.mem_cons] at mem
        rcases mem with rfl | old
        · have eq : g.origin = p.origin := by
            apply Classical.byContradiction
            intro diff
            exact stop (Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr diff)))
          exact .inr ⟨p, ps, rfl, eq, rfl⟩
        · exact .inl (kept (List.mem_filter.mp old).1)

/-- Returning from a member to a sibling or the starter delivers no
ordinary call boundary, even if the resumed point names a window row. -/
theorem windowBoundary_other {C : Type} [Code C P] (c : C) (before after : Store)
    (s : Strand P) (f g : Frame P) (gs : List (Frame P)) (ctl : Control P)
    (apart : f.origin ≠ g.origin) :
    windowBoundary c before after s f (g :: gs) ctl = none := by
  cases recorded : windowBoundary c before after s f (g :: gs) ctl with
  | none => rfl
  | some b => exact (apart (windowReceiver recorded).1).elim

/-- Pop one member frame. A return to a sibling leaves the pending list
alone. Within the same origin, a newly propagated entry must have a
waiting frame in the member stack, since the suffix lies outside it. -/
theorem waitingWindowReturn {C : Type} [Code C P] {z : StrandId} (c : C)
    (before after : Store) (s : Strand P) (f g : Frame P) (gs rest : List (Frame P))
    (results : List Owned) (inside : z <+: g.origin)
    (apart : ∀ p ∈ rest, ¬ z <+: p.origin)
    (prior : ∀ x ∈ s.windows, z <+: x.1.1 → WaitingWindow x.1 (f :: g :: gs))
    (x : ActId × List WindowExtent)
    (mem : x ∈ (windowStrand { s with steps := s.steps + 1 } (g :: (gs ++ rest)) (.ret results)
      (windowBoundary c before after s f (g :: (gs ++ rest)) (.ret results))).windows)
    (localKey : z <+: x.1.1) : WaitingWindow x.1 (g :: gs) := by
  by_cases same : f.origin = g.origin
  · rcases returnWindowKey c before after s f g (gs ++ rest) results same x mem with
      ⟨old, diff⟩ | ⟨p, ps, tail, joined, key⟩
    · exact (prior x old localKey).pop (fun _ => diff)
    · cases gs with
      | nil =>
        have hp : p ∈ rest := by rw [List.nil_append] at tail; rw [tail]; exact List.mem_cons_self
        exact (apart p hp (joined ▸ inside)).elim
      | cons h hs =>
        have eq : h = p := (List.cons.inj tail).1
        subst p
        exact .here joined key
  · rw [windowBoundary_other _ _ _ _ _ _ _ _ same] at mem
    exact (prior x mem localKey).pop (fun eq => (same eq).elim)

/-- Apply the separation result to the boundary actually produced by the
row. Only frames sharing the executing frame's origin need to belong to
the member. The suffix can contain siblings and the starter. -/
theorem outsideWindows_row {C : Type} [Code C P] {z : StrandId} (c : C)
    (before after : Store) (s : Strand P) (f : Frame P) (fs : List (Frame P))
    (ctl : Control P) (localFrames : ∀ g ∈ fs, f.origin = g.origin → z <+: g.act.1) :
    (windowStrand { s with steps := s.steps + 1 } fs ctl
      (windowBoundary c before after s f fs ctl)).windows.filter (outsideWindow z) =
      s.windows.filter (outsideWindow z) := by
  cases fs with
  | nil => cases ctl <;> rfl
  | cons g gs =>
    cases recorded : windowBoundary c before after s f (g :: gs) ctl with
    | none => cases ctl <;> rfl
    | some b =>
      obtain ⟨same, caller⟩ := windowReceiver recorded
      refine outsideWindows_step { s with steps := s.steps + 1 } ctl g gs b ?_ ?_
      · rw [caller]
        exact localFrames g List.mem_cons_self same
      · intro p ps tail parent
        subst gs
        exact localFrames p (List.mem_cons_of_mem _ List.mem_cons_self) (same.trans parent)

/-- At the last return every temporary entry must have been discharged.
Together with preservation of the outside entries this recovers the
starter's entire list, including its order. -/
theorem outsideWindows_back {z : StrandId} {s current : Strand P}
    (kept : s.windows.filter (outsideWindow z) = current.windows)
    (done : ∀ x ∈ s.windows, ¬ z <+: x.1.1) : s.windows = current.windows := by
  rw [← kept]
  symm
  apply List.filter_eq_self.mpr
  intro x hx
  have away : z.isPrefixOf x.1.1 = false :=
    Bool.eq_false_iff.mpr fun h => done x hx (List.isPrefixOf_iff_prefix.mp h)
  simp [outsideWindow, away]

/-- When the last helper returns to the member's only frame, all local
entries are owed to that frame. No change can pass into the paused suffix. -/
theorem lastHelperWindows {C : Type} [Code C P] {z : StrandId} (c : C)
    (before after : Store) (s current : Strand P) (f g : Frame P) (rest : List (Frame P))
    (results : List Owned) (same : f.origin = g.origin) (inside : z <+: g.origin)
    (act : g.act.1 = g.origin) (apart : ∀ p ∈ rest, ¬ z <+: p.origin)
    (kept : s.windows.filter (outsideWindow z) = current.windows)
    (owed : ∀ x ∈ s.windows, z <+: x.1.1 → x.1 = g.act) :
    (windowStrand { s with steps := s.steps + 1 } (g :: rest) (.ret results)
      (windowBoundary c before after s f (g :: rest) (.ret results))).windows =
      current.windows := by
  have away (p : Frame P) (hp : p ∈ rest) (eq : g.origin = p.origin) : False :=
    apart p hp (eq ▸ inside)
  apply outsideWindows_back (z := z)
  · refine (outsideWindows_row c before after s f (g :: rest) (.ret results) ?_).trans kept
    intro p hp eq
    rcases List.mem_cons.mp hp with rfl | tail
    · exact act.symm ▸ inside
    · exact (away p tail (same.symm.trans eq)).elim
  · intro x hx localKey
    rcases returnWindowKey c before after s f g rest results same x hx with
      ⟨old, diff⟩ | ⟨p, ps, tail, eq, _⟩
    · exact diff (owed x old localKey)
    · exact away p (by rw [tail]; exact List.mem_cons_self) eq

/-- The starter's record keeps following the child's frames and mode. -/
theorem stackMove {current s t : Strand P} {rest F tf : List (Frame P)} {tm : Mode P}
    (hs : s = { current with
      frames := t.frames ++ rest, mode := t.mode, pending := s.pending, holding := s.holding,
      readOnly := s.readOnly, steps := s.steps })
    (mode : tm = t.mode) (frames : F = tf ++ rest) (k : Nat) (pend : List Pending) :
    ({ s with steps := k, frames := F, pending := pend } : Strand P) =
      { current with
        frames := tf ++ rest, mode := tm, pending := pend, holding := s.holding,
        readOnly := s.readOnly, steps := k } := by
  subst frames
  subst mode
  exact (congrArg (fun x : Strand P => ({ x with steps := k, frames := tf ++ rest, pending := pend } : Strand P))
    hs).trans rfl

/-- Once the child has returned, the starter's record is the one it had on
entry but its steps. -/
theorem stackBack {current s t : Strand P} {rest : List (Frame P)}
    (hs : s = { current with
      frames := t.frames ++ rest, mode := t.mode, pending := s.pending, holding := s.holding,
      readOnly := s.readOnly, steps := s.steps })
    (mode : t.mode = current.mode) (pending : s.pending = current.pending)
    (holding : s.holding = current.holding) (readOnly : s.readOnly = current.readOnly) (k : Nat) :
    ({ s with steps := k, frames := rest } : Strand P) = { current with frames := rest, steps := k } := by
  rw [mode, pending, holding, readOnly] at hs
  exact (congrArg (fun x : Strand P => ({ x with steps := k, frames := rest } : Strand P)) hs).trans rfl

end ReplayPlaces
end Kernel
