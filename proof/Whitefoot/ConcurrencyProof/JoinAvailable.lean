import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.Judgments
import Whitefoot.OwnProofs.Overlap

/-! # Availability of targets and returned copies at a ready join (#1128)

Each completed child agrees with its isolated return on places protected
from other branches. A change to a target would therefore require two
branches capable of changing it. The permission compares those branches
even when their two steps are witnessed by different paths to the join.
-/

namespace Kernel
namespace JoinProtection

variable {C P Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {b : MemberSite P} {m n : Machine P}
  {env : Env} {y : StrandId} {st : Strand P} {ids : List StrandId} {k : MemberKey}
  {p : Place}

private theorem identical (s : Store) (p : Place) : PlaceAgrees s s p :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem reverse {s t : Store} (h : PlaceAgrees s t p) : PlaceAgrees t s p :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

private theorem chain {s t u : Store} (a : PlaceAgrees s t p) (b : PlaceAgrees t u p) :
    PlaceAgrees s u p :=
  ⟨a.1.trans b.1, fun q hq => (a.2 q hq).trans (b.2 q hq)⟩

private theorem atPlace {s t : Store} (a : PlaceAgrees s t p) : s.get? p = t.get? p :=
  a.2 _ (ov_covers_refl _)

private theorem defined {s t : Store} {a : Access} {hs : List ObjId}
    (h : PlaceAgrees s t a.place) (d : a.defined t hs = true) : a.defined s hs = true := by
  simpa only [Access.defined, Store.holds, h.1, atPlace h] using d

private theorem atTarget {r : StrandReach} {cl : Cell} {a : Access}
    (h : a ∈ cl.reductionAccesses r) : a.place = cl.cell.redirectBy r.redirect := by
  cases family : cl.family <;> simp [Cell.reductionAccesses, family] at h
  · rcases h with rfl | rfl <;> rfl
  · subst a
    rfl

private theorem writeAt (r : StrandReach) (cl : Cell) :
    ({ kind := .write, place := cl.cell.redirectBy r.redirect } : Access) ∈
      cl.reductionAccesses r := by
  cases family : cl.family <;> simp [Cell.reductionAccesses, family]

/-- The separating judgment used for this particular pair, with its proof
steps in the certified case. -/
private theorem pairAt {o : StrandId} {site count i j : Nat} {a d : FootAccess Q}
    (fits : (V o site).fitsLaunch true count = true) (permitted : (V o site).permits J = true)
    (hi : i < count) (hj : j < count) (ne : i ≠ j)
    (ha : a ∈ ((V o site).member i).accesses) (hd : d ∈ ((V o site).member j).accesses) :
    ∃ sep, pairOk sep ((V o site).acc J) a d = true ∧
      ∀ x z, sep x z = .proved → J.separate x z = .proved ∨
        ∃ l basis rels, V o site = .certified l ∧
          judgeProofSteps (J.steps l) basis l.steps = .ok rels ∧
          J.separateWith rels x z = .proved := by
  cases view : V o site with
  | run ms =>
    rw [view] at fits permitted ha hd
    simp [SiteView.fitsLaunch] at fits
    have li : i < ms.length := by omega
    have lj : j < ms.length := by omega
    simp only [SiteView.permits, Judges.runPermits, List.all_eq_true, List.mem_range] at permitted
    have ok := permitted i li j lj
    simp [ne, List.getElem?_eq_getElem li, List.getElem?_eq_getElem lj,
      Judges.pairPermits] at ok
    simp [SiteView.member, List.getD, li, lj] at ha hd
    exact ⟨J.separate, ok.2 a ha d hd, fun _ _ h => .inl h⟩
  | loop it =>
    rw [view] at permitted ha hd
    simp [SiteView.permits, Judges.loopPermits, Judges.pairPermits] at permitted
    exact ⟨J.separate, permitted.2 a ha d hd, fun _ _ h => .inl h⟩
  | certified l =>
    rw [view] at permitted ha hd
    simp [SiteView.permits, Judges.certifiedPermits] at permitted
    obtain ⟨basis, rels, steps, pairs⟩ := steps_hold_of_certificate J l permitted.1
    exact ⟨J.separateWith rels, pairOk_of_firstOverlapping_none _ _ _ pairs a d ha hd,
      fun _ _ h => .inr ⟨l, basis, rels, rfl, steps, h⟩⟩

/-- A change made below a direct child must be visible to the permission
at the common site. A write covering the target cannot have been made
under any original cell, since there it would reach a private copy. -/
private structure Change (V : Views Q) (den : Denotes Q) (m : Machine P)
    (b : MemberSite P) (ids : List StrandId) (p : Place) (origin : StrandId) : Prop where
  witness : ∃ z key a, z ∈ ids ∧ b.Starts z key ∧ z <+: origin ∧
    AccessCovered V den m z key a ∧ a.writes = true ∧ a.place.covers p = true ∧
    (¬ OwnRoot z a.place.root) ∧ ∀ cl ∈ b.cells, cl.cell.covers a.place ≠ true

section
variable [Code C P] {c : C}

private theorem incompatible (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) {z w : StrandId} {l : MemberKey} {a d : Access}
    (xz : b.Starts z k) (xw : b.Starts w l) (different : z ≠ w)
    (ac : AccessCovered V den m z k a) (dc : AccessCovered V den m w l d)
    (aw : a.writes = true) (dw : d.writes = true)
    (ap : a.place.covers p = true) (dp : d.place.covers p = true)
    (oldA : ¬ OwnRoot z a.place.root) (oldD : ¬ OwnRoot w d.place.root)
    (away : ∀ cl ∈ b.cells, cl.cell.covers a.place ≠ true) : False := by
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, choice, step, rest⟩ := launch
  have through : PassesThrough c env m b.before := ⟨pre, .step _ _ _ _ step rest⟩
  obtain ⟨fits, numbers, cells⟩ := facts.faithful.sites.1 _ _ _ _ _ _ _ _ _
    through (List.mem_of_find?_eq_some current) run pending stack row
  rw [choice] at fits
  obtain ⟨ko, ks, _, ki, kz, _⟩ := xz
  obtain ⟨lo, ls, _, li, lw, _⟩ := xw
  rw [ko] at ks kz
  rw [lo] at ls lw
  have ne : k.index ≠ l.index := by
    intro eq
    rw [eq] at kz
    exact different (kz.trans lw.symm)
  obtain ⟨_, u, hu, ownU, wu, locU⟩ := ac.resolve_left oldA
  obtain ⟨_, v, hv, ownV, wv, locV⟩ := dc.resolve_left oldD
  rw [ko, ks] at hu locU
  rw [lo, ls] at hv locV
  obtain ⟨sep, ok, reflects⟩ := pairAt fits (facts.permitted _ _ choice) ki li ne hu hv
  have noAcc : accumulatingPair ((V b.frame.origin
      (b.before.counts b.frame.origin).sites).acc J) u.use v.use = false := by
    cases useU : u.use.cell? with
    | none => simp [accumulatingPair, useU]
    | some i =>
      cases useV : v.use.cell? with
      | none => simp [accumulatingPair, useU, useV]
      | some j =>
        by_cases h : i < b.cells.length
        · have entry := List.getElem?_eq_getElem h
          obtain ⟨q, eq, cell⟩ := (cells i _ entry).2 k.index u hu useU
          rcases locU with absent | ⟨q', x, someQ, dx, covers⟩
          · simp [eq] at absent
          · have same := Option.some.inj (someQ.symm.trans eq)
            subst q'
            rw [cell x dx] at covers
            exact (away _ (List.getElem_mem h) covers).elim
        · have miss := numbers i
          simp [h] at miss
          simp [accumulatingPair, useU, useV, miss]
  have left := wu aw
  have right := wv dw
  simp only [pairOk, ownU, ownV, left, right, noAcc, Bool.false_or, Bool.true_or,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  rcases locU with absent | ⟨q, x, hq, dx, xa⟩
  · simp [absent] at ok
  rcases locV with absent | ⟨r, t, hr, dt, td⟩
  · simp [absent] at ok
  have proof : sep q r = .proved := by simpa [hq, hr] using ok
  have disjoint := facts.separation _ _ _ _ _ _ _ _ ne dx dt (reflects q r proof)
  have bad := ov_apart_of_covers disjoint (ov_covers_trans xa ap) (ov_covers_trans td dp)
  simp [Place.overlaps, ov_covers_refl] at bad

/-- A path on which the endpoints disagree has a step that fails to
preserve the place. -/
private theorem changed {start : Machine P} (path : Reaches c env start m)
    (bad : ¬ PlaceAgrees start.store m.store p) :
    ∃ u v s, Reaches c env start u ∧ stepBy c env u s = some v ∧ Reaches c env v m ∧
      ¬ PlaceAgrees u.store v.store p := by
  induction path with
  | refl => exact (bad (identical _ _)).elim
  | step a b d s step rest ih =>
    by_cases h : PlaceAgrees a.store b.store p
    · obtain ⟨u, v, r, first, next, last, diff⟩ := ih (fun eq => bad (chain h eq))
      exact ⟨u, v, r, .step _ _ _ _ step first, next, last, diff⟩
    · exact ⟨a, b, s, .refl _, step, rest, h⟩

/-- The two steps need not lie on one chosen path. Each is judged at
the same launch with the covers of the common endpoint. -/
private theorem protectedTarget (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (outside : OutsidePreserves c env b.start m y p)
    (internal : ∀ u v s, Reaches c env b.start u → stepBy c env u s = some v →
      Reaches c env v m → y <+: u.originOf s → ¬ PlaceAgrees u.store v.store p →
      Change V den m b ids p (u.originOf s))
    (alone : ∀ z ∈ ids, OutsidePreserves c env b.start m z p →
      PlaceAgrees m.store b.start.store p) : PlaceAgrees m.store b.start.store p := by
  by_contra bad
  obtain ⟨u, v, s, pre, step, post, diff⟩ :=
    changed launch.2.2.2.2.2.2.2.2 (fun h => bad (reverse h))
  have inside : y <+: u.originOf s := by
    by_contra h
    exact diff (outside u v s pre step post h)
  obtain ⟨z, key, a, hz, xz, _, ac, aw, ap, oldA, away⟩ :=
    (internal u v s pre step post inside diff).witness
  apply bad
  apply alone z hz
  intro u' v' s' pre' step' post' other
  by_contra diff'
  have inside' : y <+: u'.originOf s' := by
    by_contra h
    exact diff' (outside u' v' s' pre' step' post' h)
  obtain ⟨w, l, d, _, xw, under, dc, dw, dp, oldD, _⟩ :=
    (internal u' v' s' pre' step' post' inside' diff').witness
  exact incompatible facts launch xz xw (fun e => other (e ▸ under)) ac dc aw dw ap dp
    oldA oldD away


/-- Facts from a completed child's comparison and the contribution law
at its actual initial copies. -/
private structure Returned (c : C) (env : Env) (T : Place → Owned → Prop)
    (m : Machine P) (b : MemberSite P) (z : StrandId) (key : MemberKey)
    (child : Strand P) (u : Machine P) : Prop where
  done : child.completed = true
  result : child.resultTo = none
  newKey : (z, key) ∉ b.before.members
  position : MemberPosition c env m z key child b.start u
  clear : ∀ e ∈ u.trace.toList.drop b.start.trace.size, ∀ a, e.kind = .access a →
    ∀ cl ∈ b.cells, a.place.overlaps (b.starter.reached cl.cell) = false
  leaves : ∀ i cl, b.cells[i]? = some cl →
    let p := copyPlace (z, 0) i
    cl.family.Leaves (T cl.cell) cl.family.initialCopy cl.family.initialCopy
      (u.store.get? p) (u.store.get? p)

private theorem returned (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) (z : StrandId) (hz : z ∈ ids) :
    ∃ key child u, Returned c env T m b z key child u := by
  obtain ⟨child, key, current, member, fresh, complete⟩ := ready.wait.children z hz
  have done : child.completed = true := by
    have all := ready.ready
    unfold waitingAtJoin at all
    have h := List.find?_eq_none.mp all z hz
    simpa [current] using h
  obtain ⟨u, pos⟩ := complete done
  obtain ⟨t, seen, control, _⟩ := pos.control
  obtain ⟨_, ended, _, _, _, _, _, _, _, _, result, _⟩ := control
  obtain ⟨initial, starts, both⟩ := (facts.sites b ready.wait.launch).2 z key member fresh
  obtain ⟨_, v, _, _, _, _, _, _, _, clean, last⟩ :=
    both _ _ starts starts u pos.alone
  refine ⟨key, child, u, done, result, fresh, pos, ?_, ?_⟩
  · intro e he a ha cl hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have ok := clean e he a ha i _ (List.getElem?_eq_getElem hi)
    simp only [Cell.copyAccess, Bool.and_eq_true_iff] at ok
    simpa [Strand.reached] using ok.1
  · intro i cl hi
    have h := last t seen (ended.symm.trans done) i cl hi
    dsimp only at h ⊢
    rw [initial i cl hi] at h
    cases family : cl.family with
    | op identity combine =>
      rw [family] at h
      obtain ⟨d, hd, eq, _⟩ := h
      exact ⟨d, hd, eq, eq⟩
    | mark value =>
      rw [family] at h
      rcases h with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact .inl ⟨eq, eq⟩
      · exact .inr ⟨eq, eq⟩

private theorem typedCopy {f : Family} {U : Owned → Prop} {value : Option Held}
    (law : f.Lawful U) (mark : ∀ v, f = .mark v → U v)
    (leaves : f.Leaves U f.initialCopy f.initialCopy value value) :
    f.Holds U value ∧ (value = none ∨ ∃ v, value = some (.owned v) ∧ U v) := by
  cases f with
  | op identity combine =>
    obtain ⟨d, hd, eq, _⟩ := leaves
    rw [eq]
    have typed := law.2.1 identity d law.1 hd
    exact ⟨typed, .inr ⟨_, rfl, typed⟩⟩
  | mark v =>
    refine ⟨trivial, ?_⟩
    rcases leaves with ⟨eq, _⟩ | ⟨eq, _⟩
    · exact .inr ⟨_, eq, mark v rfl⟩
    · exact .inl eq

private theorem lawful (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (cl : Cell) (hc : cl ∈ b.cells) :
    cl.family.Lawful (T cl.cell) ∧
    cl.family.Holds (T cl.cell) (b.store.get? (b.starter.reached cl.cell)) := by
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, _, step, rest⟩ := launch
  exact facts.lawful _ _ _ _ _ _ _ _ _ _ ⟨pre, .step _ _ _ _ step rest⟩
    (List.mem_of_find?_eq_some current) run pending stack row hc

private theorem targetStorage {u : Machine P} {t : Strand P} {cl : Cell}
    (targets : b.Targets V den T) (hc : cl ∈ b.cells)
    (holds : t.reach.holding = b.starter.reach.holding) :
    MemberStorage u t (b.starter.reached cl.cell) := by
  have write := ((targets.2 cl hc).2 _ (writeAt _ _)).2.1
  have admit : (Access.mk .write (b.starter.reached cl.cell) false false).admitted
      b.starter.writes = true := (Bool.and_eq_true_iff.mp write).2
  unfold MemberStorage
  cases root : (b.starter.reached cl.cell).root with
  | binding => trivial
  | state o =>
    rw [holds]
    simp only [Access.admitted, root, Strand.writes, StrandReach.writeHolding] at admit
    split at admit
    · simp at admit
    · exact List.contains_iff_mem.mp admit
  | constant | frozen | word => simp [Access.admitted, root] at admit

/-- Machine facts over the interval ending immediately before reduction.
The isolated side only needs to preserve a target with no access to it. -/
private structure Interval (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (m : Machine P) (b : MemberSite P) (ids : List StrandId) (y : StrandId)
    (st : Strand P) : Prop where
  id : st.id = y
  frames : ∃ fs, st.frames = b.frame :: fs
  reach : st.reach = b.starter.reach
  bound : ∀ cl ∈ b.cells, PlaceAgrees b.start.store b.store (b.starter.reached cl.cell)
  separate : ∀ cl ∈ b.cells, ∀ z ∈ ids, ∀ name,
    (b.starter.reached cl.cell).root ≠ .binding (z, 0) name
  active : ∀ z ∈ ids, (z, 0) ∈ m.store.acts
  copies : ∀ z ∈ ids, ∀ i, OutsidePreserves c env b.start m z (copyPlace (z, 0) i)
  internal : ∀ cl ∈ b.cells, ∀ u v s, Reaches c env b.start u → stepBy c env u s = some v →
    Reaches c env v m → y <+: u.originOf s →
    ¬ PlaceAgrees u.store v.store (b.starter.reached cl.cell) →
    Change V den m b ids (b.starter.reached cl.cell) (u.originOf s)
  solo : ∀ cl ∈ b.cells, ∀ z ∈ ids, ∀ u t,
    StepsAlone c env.solo z (fun _ => True) b.start u → u.strand? z = some t →
    (∀ e ∈ u.trace.toList.drop b.start.trace.size, ∀ a, e.kind = .access a →
      a.place.overlaps (b.starter.reached cl.cell) = false) →
    t.reach.holding = b.starter.reach.holding ∧
      PlaceAgrees u.store b.start.store (b.starter.reached cl.cell)

private theorem inputs (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n)
    (interval : Interval c env V den m b ids y st) : JoinAvailable c env T m y st b ids := by
  have targets := (facts.sites b ready.wait.launch).1
  have resources : m.exhausted env = false := by
    simp [Machine.exhausted, facts.inexhaustible]
  refine ⟨ready.live, resources, ready.wait.current, interval.id, ready.running,
    ready.wait.pending, ready.wait.waiting, interval.frames, interval.reach, ?_, ?_, ?_⟩
  · simpa only [Strand.reached, interval.reach] using targets.1
  · intro cl hc
    have outside : OutsidePreserves c env b.start m y (b.starter.reached cl.cell) :=
      ready.targets cl hc _ (writeAt _ _)
    have same := protectedTarget facts ready.wait.launch outside (interval.internal cl hc)
      (by
        intro z hz kept
        obtain ⟨key, child, u, h⟩ := returned facts ready z hz
        obtain ⟨t, seen, _, compare⟩ := h.position.control
        obtain ⟨holds, intact⟩ := interval.solo cl hc z hz u t h.position.alone seen
          (fun e he a ha => h.clear e he a ha cl hc)
        exact chain (compare _ (targetStorage targets hc holds) kept) intact)
    have agree := chain same (interval.bound cl hc)
    obtain ⟨law, contents⟩ := lawful facts ready.wait.launch cl hc
    simp only [Strand.reached, Strand.writes, interval.reach]
    refine ⟨law, ?_, agree, interval.separate cl hc, ?_⟩
    · rw [← atPlace agree] at contents
      exact contents
    · intro a ha
      apply defined _ ((targets.2 cl hc).2 a ha).2.1
      rw [atTarget ha]
      exact agree
  · intro z hz
    obtain ⟨key, child, u, h⟩ := returned facts ready z hz
    refine ⟨interval.active z hz, child, key, u, h.done, h.result, h.newKey, h.position, ?_⟩
    intro i cl hi
    have hc := List.mem_of_getElem? hi
    obtain ⟨t, _, _, compare⟩ := h.position.control
    have eq := atPlace (compare _ (by trivial) (interval.copies z hz i))
    refine ⟨eq, ?_⟩
    rw [eq]
    apply typedCopy (lawful facts ready.wait.launch cl hc).1 _ (h.leaves i cl hi)
    intro v family
    have mark := (targets.2 cl hc).1
    rw [family] at mark
    exact mark.1

end
end JoinProtection
end Kernel
