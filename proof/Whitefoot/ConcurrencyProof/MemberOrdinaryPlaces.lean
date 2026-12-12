import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.Judgments
import Whitefoot.OwnProofs.Overlap

/-! # Outside writes to ordinary places and pending reduction targets (#1121)

A prospective access and an outside write can belong to different runs.
Compare their covers at the direct siblings of the common launch. A change
of activation needs only the sibling's private-root exclusion.
-/

namespace Kernel.Ordinary

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}

private theorem appendPath {m n t : Machine P} (p : Reaches c env m n) (q : Reaches c env n t) :
    Reaches c env m t := by
  induction p with
  | refl => exact q
  | step _ _ _ _ step _ ih => exact .step _ _ _ _ step (ih q)

/-- A run compares different positions. Both loops compare the iteration
with itself, under the certified relations exactly in the third case. -/
private theorem permittedPairs (v : SiteView Q) {n i j : Nat}
    (fits : v.fitsLaunch true n = true) (ok : v.permits J = true)
    (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    ∃ sep, (sep = J.separate ∨ ∃ l b rels, v = .certified l ∧
        judgeProofSteps (J.steps l) b l.steps = .ok rels ∧ sep = J.separateWith rels) ∧
      ∀ a ∈ (v.member i).accesses, ∀ d ∈ (v.member j).accesses,
        pairOk sep (v.acc J) a d = true := by
  cases v with
  | run ms =>
    simp [SiteView.fitsLaunch] at fits
    have h : i < ms.length := by omega
    have h' : j < ms.length := by omega
    simp only [SiteView.permits, Judges.runPermits, List.all_eq_true, List.mem_range] at ok
    have pair := ok i h j h'
    simp [ne, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
      Judges.pairPermits, List.all_eq_true] at pair
    refine ⟨J.separate, .inl rfl, ?_⟩
    simpa [SiteView.member, SiteView.acc, List.getD, h, h'] using pair.2
  | loop it =>
    simp [SiteView.permits, Judges.loopPermits, Judges.pairPermits, List.all_eq_true] at ok
    exact ⟨J.separate, .inl rfl, ok.2⟩
  | certified l =>
    simp [SiteView.permits, Judges.certifiedPermits] at ok
    obtain ⟨b, rels, steps, pairs⟩ := steps_hold_of_certificate J l ok.1
    exact ⟨J.separateWith rels, .inr ⟨l, b, rels, rfl, steps, rfl⟩,
      fun a ha d hd => pairOk_of_firstOverlapping_none _ _ _ pairs a d ha hd⟩

private theorem differentRoots {z w : StrandId} {k l : MemberKey} {b : MemberSite P}
    (left : b.Starts z k) (right : b.Starts w l) (ne : k.index ≠ l.index) :
    ∀ r, OwnRoot z r → ¬ OwnRoot w r := by
  have apart : ∀ o, z <+: o → w <+: o → False := by
    intro o hz hw
    obtain ⟨zs, ez⟩ := hz
    obtain ⟨ws, ew⟩ := hw
    have eq := ez.trans ew.symm
    rw [left.2.2.2.2.1, right.2.2.2.2.1, left.1, right.1] at eq
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.append_cancel_left_eq, List.cons.injEq] at eq
    exact ne (Nat.add_left_cancel eq.1)
  intro r
  cases r <;> simp only [OwnRoot, ownRootB, List.isPrefixOf_iff_prefix] <;>
    first | exact apart _ | simp

/-- The successful checked row ends with a control that names no copies. -/
private theorem checkedControl {r : StrandReach} {s s' : Store} {row : Row P}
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
    split at run <;> [skip; cases run]
    simp only [execRow] at run
    repeat' first | exact ih _ run | split at run | cases run
  | write p h next ih =>
    simp only [Row.checkCopyNames] at run
    split at run <;> [skip; cases run]
    simp only [execRow] at run
    split at run
    · exact ih run
    · cases run

private theorem originalCell {b : MemberSite P} {m : Machine P}
    (facts : MemberFacts c env J V den T m) (site : b.Occurs c env m)
    (cl : Cell) (mem : cl ∈ b.cells) : cl.cell.outsideCopies = true := by
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, rest⟩ := site
  have check := facts.names b.before b.starter.id ⟨path, b.start, step, rest⟩
    b.starter b.frame fs b.store evs _ present mode pending frames row
  have names := checkedControl check
  simp only [Control.outsideCopies, Bool.and_eq_true] at names
  apply List.all_eq_true.mp names.1
  exact List.mem_append_left _ (List.mem_map.mpr ⟨cl, mem, rfl⟩)

private def CopyNames (r : StrandReach) : Prop :=
  ∀ e ∈ r.redirect, e.2.outsideCopies = false

private theorem redirectedAway {r : StrandReach} {p cl copy : Place}
    (mem : (cl, copy) ∈ r.redirect) (orig : cl.outsideCopies = true)
    (copies : CopyNames r) : cl.covers (p.redirectBy r.redirect) ≠ true := by
  intro cover
  unfold Place.redirectBy at cover
  cases h : r.redirect.find? (fun (c, _) => c.covers p) with
  | none =>
    rw [h] at cover
    have missing := List.find?_eq_none.mp h (cl, copy) mem
    simp [cover] at missing
  | some e =>
    obtain ⟨c, q⟩ := e
    rw [h] at cover
    have eq : q.root = cl.root := (ov_covers_iff.mp cover).1
    have no := copies _ (List.mem_of_find?_eq_some h)
    change q.outsideCopies = false at no
    unfold Place.outsideCopies at no orig
    rw [eq, orig] at no
    contradiction

/-- The comparison uses the actual ancestor's redirects. The divergence
witness can describe another path to the same member key. -/
private theorem awayFromCell {start m : Machine P} {y z : StrandId} {key k : MemberKey}
    {st : Strand P} (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y key st) (names : CopyNames st.reach)
    (listed : (z, k) ∈ start.members) (taken : k.taken = true) (above : z <+: y)
    (p : Place) (d : Nat) (cell : ((V k.origin k.site).acc J d).isSome = true)
    (a : FootAccess Q) (mem : a ∈ ((V k.origin k.site).member k.index).accesses)
    (use : a.use.cell? = some d) :
    ∃ q, a.place = some q ∧ ∀ x, den k.origin k.site k.index q x →
      x.covers (st.reached p) ≠ true := by
  obtain ⟨b, site, birth, _, keep⟩ := hist.ancestors z k listed taken above
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, rest⟩ := site
  have valid := facts.faithful.sites.1 b.before b.starter b.frame fs b.store evs b.entries
    b.cells b.next ⟨path, .step _ _ _ _ step rest⟩ (List.mem_of_find?_eq_some present)
    mode pending frames row
  rw [birth.2.1, birth.1] at cell mem ⊢
  rw [valid.2.1] at cell
  have hd := of_decide_eq_true cell
  have look := List.getElem?_eq_getElem hd
  obtain ⟨q, hq, chosen⟩ := (valid.2.2 d _ look).2 k.index a mem use
  obtain ⟨_, _, _, _, through, _⟩ := hist.birth
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, suffix, entries⟩ :=
    keep start (.refl _) through
  have orig := originalCell facts site _ (List.getElem_mem hd)
  have member := entries d _ look
  obtain ⟨xs, he⟩ := suffix
  refine ⟨q, hq, fun x hx => ?_⟩
  rw [chosen x hx]
  apply redirectedAway (p := p) (copy := copyPlace (z, 0) d) _ orig names
  rw [← he]
  exact List.mem_append_right _ member


private theorem sameView {b : MemberSite P} {z w : StrandId} {k l : MemberKey}
    (left : b.Starts z k) (right : b.Starts w l) :
    l.origin = k.origin ∧ l.site = k.site := by
  exact ⟨right.1.trans left.1.symm, by rw [right.2.1, left.2.1, right.1, left.1]⟩

/-- An activation change can be excluded even when it emitted no access. -/
private theorem notOtherRoot {z w : StrandId} {k l : MemberKey} {b : MemberSite P}
    {n : Machine P} {a : Access} (left : b.Starts z k) (right : b.Starts w l)
    (ne : k.index ≠ l.index) (cov : AccessCovered V den n z k a)
    (member : (w, l) ∈ n.members) : ¬ OwnRoot w a.place.root := by
  rcases cov with own | ⟨excl, _⟩
  · exact differentRoots left right ne _ own
  · exact excl w l member (sameView left right).1 (sameView left right).2

private theorem ownAncestor {z y : StrandId} {r : Root} (above : z <+: y)
    (own : OwnRoot y r) : OwnRoot z r := by
  cases r <;> simp only [OwnRoot, ownRootB, List.isPrefixOf_iff_prefix] at * <;>
    first | exact ov_prefix_trans above own | contradiction

/-- The left access comes from an isolated extension or from the starter
at a launch. Only the write on the right must occur on the actual path. -/
private theorem differentRuns {start m n : Machine P} {y z w : StrandId}
    {key k l : MemberKey} {st : Strand P} {b : MemberSite P} {a d : Access}
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y key st)
    (names : CopyNames st.reach) (site : b.Occurs c env m)
    (left : b.Starts z k) (right : b.Starts w l) (ne : k.index ≠ l.index)
    (listed : (z, k) ∈ start.members) (above : z <+: y)
    (listedR : (w, l) ∈ n.members) (listedL : (z, k) ∈ m.members)
    (prospect : AccessCovered V den n z k a)
    (source : (∃ p, a.place = st.reached p) ∨ OwnRoot y a.place.root)
    (actual : AccessCovered V den m w l d) (writing : d.writes = true) :
    d.place.overlaps a.place = false := by
  by_cases root : d.place.root = a.place.root
  case neg => exact ov_overlaps_of_root root
  have notRight := notOtherRoot left right ne prospect listedR
  have notLeft := notOtherRoot right left ne.symm actual listedL
  rw [root] at notLeft
  rcases source with ⟨p, reached⟩ | own
  case inr => exact (notLeft (ownAncestor above own)).elim
  obtain ⟨_, u, hu, un, _, uc⟩ := prospect.resolve_left notLeft
  rw [← root] at notRight
  obtain ⟨_, v, hv, vn, vw, vc⟩ := actual.resolve_left notRight
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, taken, step, rest⟩ := site
  have fits := (facts.faithful.sites.1 b.before b.starter b.frame fs b.store evs b.entries
    b.cells b.next ⟨path, .step _ _ _ _ step rest⟩ (List.mem_of_find?_eq_some present)
    mode pending frames row).1
  rw [taken] at fits
  have ok := facts.permitted _ _ taken
  rw [← left.1, ← left.2.1] at fits ok
  obtain ⟨sep, valid, pairs⟩ := permittedPairs _ fits ok left.2.2.2.1 right.2.2.2.1 ne
  obtain ⟨origin, index⟩ := sameView left right
  rw [origin, index] at hv vc
  have pair := pairs u hu v hv
  by_cases both : accumulatingPair ((V k.origin k.site).acc J) u.use v.use = true
  · unfold accumulatingPair at both
    split at both <;> try contradiction
    rename_i i j hi hj
    obtain ⟨q, hq, exclude⟩ := awayFromCell facts hist names listed left.2.2.1 above p i
      (Bool.and_eq_true_iff.mp both).2 u hu hi
    rcases uc with unknown | ⟨q', x, hq', hx, cover⟩
    · simp [hq] at unknown
    · cases Option.some.inj (hq'.symm.trans hq)
      rw [reached] at cover
      exact (exclude x hx cover).elim
  have ordinary : accumulatingPair ((V k.origin k.site).acc J) u.use v.use = false := by
    simpa using both
  have hw := vw writing
  rcases uc with ua | ⟨q, x, ua, hx, ca⟩ <;>
    rcases vc with vb | ⟨r, t, vb, ht, cd⟩ <;>
    simp [pairOk, un, vn, hw, ordinary, ua, vb] at pair
  have apart := facts.separation _ _ _ _ _ _ _ _ ne hx ht (by
    rcases valid with rfl | ⟨loop, base, rels, view, proof, rfl⟩
    · exact .inl pair
    · exact .inr ⟨loop, base, rels, view, proof, pair⟩)
  have h := ov_apart_of_covers apart ca cd
  simpa only [Place.overlaps, Bool.or_comm] using h

end Kernel.Ordinary
