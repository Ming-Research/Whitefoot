module

public import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
public import Whitefoot.ConcurrencyProof.Judgments
public import Whitefoot.OwnProofs.Overlap

/-! # Outside writes to ordinary places and pending reduction targets (#1121)

A prospective access and an outside write can belong to different runs.
Compare their covers at the direct siblings of the common launch. A change
of activation needs only the sibling's private-root exclusion.
-/

@[expose] public section


namespace Kernel.Ordinary

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {T : CellDomain}

/-- A run compares different positions. Both loops compare the iteration
with itself, under the certified relations exactly in the third case. Each
pair is judged in both orders. -/
theorem permittedPairs (v : SiteView Q) {n i j : Nat}
    (fits : v.fitsLaunch true n = true) (ok : v.permits J = true)
    (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    ∃ sep, (sep = J.separate ∨ ∃ l b rels, v = .certified l ∧
        judgeProofSteps (J.steps l) b l.steps = .ok rels ∧ sep = J.separateWith rels) ∧
      (∀ a ∈ (v.member i).accesses, ∀ d ∈ (v.member j).accesses, pairOk sep (v.acc J) a d = true) ∧
      ∀ a ∈ (v.member i).accesses, ∀ d ∈ (v.member j).accesses, pairOk sep (v.acc J) d a = true := by
  cases v with
  | run ms =>
    simp [SiteView.fitsLaunch] at fits
    have h : i < ms.length := by omega
    have h' : j < ms.length := by omega
    simp only [SiteView.permits, Judges.runPermits, List.all_eq_true, List.mem_range] at ok
    have pair := ok i h j h'
    simp [ne, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
      Judges.pairPermits, List.all_eq_true] at pair
    have back := ok j h' i h
    simp [ne.symm, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
      Judges.pairPermits, List.all_eq_true] at back
    refine ⟨J.separate, .inl rfl, ?_, fun a ha d hd => ?_⟩
    · simpa [SiteView.member, SiteView.acc, List.getD, h, h'] using pair.2
    · simp [SiteView.member, List.getD, h] at ha
      simp [SiteView.member, List.getD, h'] at hd
      exact back.2 d hd a ha
  | loop it =>
    simp [SiteView.permits, Judges.loopPermits, Judges.pairPermits, List.all_eq_true] at ok
    exact ⟨J.separate, .inl rfl, ok.2, fun a ha d hd => ok.2 d hd a ha⟩
  | certified l =>
    simp [SiteView.permits, Judges.certifiedPermits] at ok
    obtain ⟨b, rels, steps, pairs⟩ := steps_hold_of_certificate J l ok.1
    exact ⟨J.separateWith rels, .inr ⟨l, b, rels, rfl, steps, rfl⟩,
      fun a ha d hd => pairOk_of_firstOverlapping_none _ _ _ pairs a d ha hd,
      fun a ha d hd => pairOk_of_firstOverlapping_none _ _ _ pairs d a hd ha⟩

theorem differentRoots {z w : StrandId} {k l : MemberKey} {b : MemberSite P}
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

/-- A cell of a site names a place outside the copies: the launch row's
control passed the copy-name check. -/
theorem originalCell {b : MemberSite P} {m : Machine P}
    (names : CopiesUnnamedIn c env m) (site : b.Occurs c env m)
    (cl : Cell) (mem : cl ∈ b.cells) : cl.cell.outsideCopies = true := by
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, rest⟩ := site
  have check := names b.before b.starter.id ⟨path, b.start, step, rest⟩
    b.starter b.frame fs b.store evs _ present mode pending frames row
  have names := checkedControl check
  simp only [Control.outsideCopies, Bool.and_eq_true] at names
  apply List.all_eq_true.mp names.1
  exact List.mem_append_left _ (List.mem_map.mpr ⟨cl, mem, rfl⟩)

/-- A cell a strand's redirects send to a copy covers no place those
redirects give, when every redirect target is a copy. -/
theorem redirectedAway {r : StrandReach} {p copy : Place} {cl : CellPlaces}
    (mem : (cl, copy) ∈ r.redirect) (orig : cl.outsideCopies = true)
    (copies : CopyNames r) : cl.covers (p.redirectBy r.redirect) ≠ true := by
  intro cover
  unfold Place.redirectBy at cover
  cases h : r.redirect.find? (fun (c, _) => c.covers p) with
  | none =>
    rw [h] at cover
    have missing := List.find?_eq_none.mp h (cl, copy) mem
    exact missing cover
  | some e =>
    obtain ⟨c, q⟩ := e
    rw [h] at cover
    have eq : q.root = cl.root := by
      obtain ⟨x, _, part, under⟩ := (cl.covers_iff _).mp cover
      exact (ov_covers_iff.mp under).1.trans part.root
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
  have originals := originalCell facts.faithful.names site
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, rest⟩ := site
  have valid := facts.faithful.sites.1 b.before b.starter b.frame fs b.store evs b.entries
    b.cells b.next ⟨path, .step _ _ _ (.strand _) step rest⟩ (List.mem_of_find?_eq_some present)
    mode pending frames row
  rw [birth.2.1, birth.1] at cell mem ⊢
  rw [valid.2.1] at cell
  have hd := of_decide_eq_true cell
  have look := List.getElem?_eq_getElem hd
  obtain ⟨q, hq, chosen⟩ := (valid.2.2 d _ look).2 k.index a mem use
  obtain ⟨_, _, _, _, through, _⟩ := hist.birth
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, suffix, entries⟩ :=
    keep start (.refl _) through
  have orig := originals _ (List.getElem_mem hd)
  have member := entries d _ look
  obtain ⟨xs, he⟩ := suffix
  refine ⟨q, hq, fun x hx => ?_⟩
  obtain ⟨sub, part⟩ := chosen.parts x hx
  intro cover
  refine redirectedAway (p := p) (cl := (b.cells[d]'hd).places) (copy := copyPlace (z, 0) d) ?_ orig names
    ((CellPlaces.covers_iff _ _).mpr ⟨x, sub, part, cover⟩)
  rw [← he]
  exact List.mem_append_right _ member


theorem sameView {b : MemberSite P} {z w : StrandId} {k l : MemberKey}
    (left : b.Starts z k) (right : b.Starts w l) :
    l.origin = k.origin ∧ l.site = k.site := by
  exact ⟨right.1.trans left.1.symm, by rw [right.2.1, left.2.1, right.1, left.1]⟩

/-- An activation change can be excluded even when it emitted no access. -/
theorem notOtherRoot {z w : StrandId} {k l : MemberKey} {b : MemberSite P}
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

/-- Two uses of one accumulated cell each say of the cell what the site says
of its uses (`Cell.NamedBy`), where the site lists the cells its view
accumulates. -/
theorem sharedCell {acc : Nat → Option AccBy} {cells : List Cell} {u v : FootAccess Q} {A D : Q → Cell → Prop}
    (listed : ∀ i, (acc i).isSome = decide (i < cells.length))
    (useU : ∀ (i : Nat) (cl : Cell), cells[i]? = some cl → u.use.cell? = some i →
      ∃ q, u.place = some q ∧ A q cl)
    (useV : ∀ (i : Nat) (cl : Cell), cells[i]? = some cl → v.use.cell? = some i →
      ∃ q, v.place = some q ∧ D q cl)
    (both : accumulatingPair acc u.use v.use = true) :
    ∃ cl ∈ cells, u.use.cell? ≠ none ∧ v.use.cell? ≠ none ∧
      (∃ q, u.place = some q ∧ A q cl) ∧ ∃ q, v.place = some q ∧ D q cl := by
  unfold accumulatingPair at both
  split at both <;> try contradiction
  rename_i i j hi hj
  have parts := Bool.and_eq_true_iff.mp both
  have same : i = j := by simpa using parts.1
  subst same
  have hd : i < cells.length := of_decide_eq_true ((listed i).symm.trans parts.2)
  have look := List.getElem?_eq_getElem hd
  exact ⟨_, List.getElem_mem hd, by simp [hi], by simp [hj], useU i _ look hi, useV i _ look hj⟩

/-- Of a pair the judgment permits, one of which writes, both places are
resolved. -/
theorem placesNamed {sep : Q → Q → Derived} {acc : Nat → Option AccBy} {u v : FootAccess Q}
    {cells : List Cell} {A D : Q → Cell → Prop} (un : u.own = false) (vn : v.own = false)
    (writes : (u.use.writes || v.use.writes) = true)
    (shared : accumulatingPair acc u.use v.use = true → ∃ cl ∈ cells, u.use.cell? ≠ none ∧
      v.use.cell? ≠ none ∧ (∃ q, u.place = some q ∧ A q cl) ∧ ∃ q, v.place = some q ∧ D q cl)
    (pair : pairOk sep acc u v = true) : (∃ q, u.place = some q) ∧ ∃ r, v.place = some r := by
  cases both : accumulatingPair acc u.use v.use with
  | true =>
    obtain ⟨_, _, _, _, ⟨q, hq, _⟩, r, hr, _⟩ := shared both
    exact ⟨⟨q, hq⟩, r, hr⟩
  | false =>
    cases hq : u.place with
    | none => simp [pairOk, un, vn, writes, both, hq] at pair
    | some q =>
      cases hr : v.place with
      | none => simp [pairOk, un, vn, writes, both, hq, hr] at pair
      | some r => exact ⟨⟨q, rfl⟩, r, rfl⟩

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
    (source : (∃ p, a.place.covers (st.reached p) = true) ∨ OwnRoot y a.place.root)
    (actual : AccessCovered V den m w l d) (writing : d.writes = true) :
    d.place.overlaps a.place = false := by
  by_cases root : d.place.root = a.place.root
  case neg => exact ov_overlaps_of_root root
  have notRight := notOtherRoot left right ne prospect listedR
  have notLeft := notOtherRoot right left ne.symm actual listedL
  rw [root] at notLeft
  rcases source with ⟨p, reached⟩ | own
  case inr => exact (notLeft (ownAncestor above own)).elim
  rw [← root] at notRight
  have writable := actual.notImmutable notRight writing
  rw [root] at writable
  obtain ⟨u, hu, un, _, uc⟩ := prospect.listed notLeft writable
  obtain ⟨_, v, hv, vn, vw, vc⟩ := (actual.ofWrite writing).resolve_left notRight
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, taken, step, rest⟩ := site
  obtain ⟨fits, accSome, cellsDen⟩ := facts.faithful.sites.1 b.before b.starter b.frame fs b.store evs b.entries
    b.cells b.next ⟨path, .step _ _ _ (.strand _) step rest⟩ (List.mem_of_find?_eq_some present)
    mode pending frames row
  rw [taken] at fits
  have ok := facts.permitted _ _ taken
  rw [← left.1, ← left.2.1] at fits ok accSome cellsDen
  obtain ⟨sep, valid, pairs, backs⟩ := permittedPairs _ fits ok left.2.2.2.1 right.2.2.2.1 ne
  obtain ⟨origin, index⟩ := sameView left right
  rw [origin, index] at hv vc
  have pair := pairs u hu v hv
  have back := backs u hu v hv
  have hw := vw writing
  have shared := sharedCell accSome (fun i cl look => (cellsDen i cl look).2 k.index u hu)
    (fun i cl look => (cellsDen i cl look).2 l.index v hv)
  rcases or_assoc.mpr uc with uc | ⟨_, q, x, ua, hx, ca, stands⟩
  case inr =>
    -- The left access reads a word that says where a place of its view is.
    obtain ⟨_, r, hr⟩ := placesNamed un vn (by rw [hw, Bool.or_true]) shared pair
    obtain ⟨r', t, hr', ht, cd⟩ := vc.resolve_left (by simp [hr])
    cases Option.some.inj (hr'.symm.trans hr)
    have h := word_of_pair facts.faithful.positions valid ne hv un vn ua hr hw hx ht (fun both => by
      obtain ⟨_, _, use, _, ⟨_, e, chosenA⟩, _, e', chosenD⟩ := shared both
      cases Option.some.inj (e.symm.trans ua)
      cases Option.some.inj (e'.symm.trans hr)
      obtain ⟨x, there, found⟩ := stands.resolve_left use
      obtain ⟨_, part⟩ := chosenD.parts t ht
      exact chosenA.words x _ there found _ _ part) pair back
    have h := ov_apart_of_covers h ca cd
    simpa only [Place.overlaps, Bool.or_comm] using h
  by_cases both : accumulatingPair ((V k.origin k.site).acc J) u.use v.use = true
  · unfold accumulatingPair at both
    split at both <;> try contradiction
    rename_i i j hi hj
    obtain ⟨q, hq, exclude⟩ := awayFromCell facts hist names listed left.2.2.1 above p i
      (Bool.and_eq_true_iff.mp both).2 u hu hi
    rcases uc with unknown | ⟨q', x, hq', hx, cover⟩
    · simp [hq] at unknown
    · cases Option.some.inj (hq'.symm.trans hq)
      exact (exclude x hx (ov_covers_trans cover reached)).elim
  have ordinary : accumulatingPair ((V k.origin k.site).acc J) u.use v.use = false := by
    simpa using both
  rcases uc with ua | ⟨q, x, ua, hx, ca⟩ <;>
    rcases vc with vb | ⟨r, t, vb, ht, cd⟩ <;>
    simp [pairOk, un, vn, hw, ordinary, ua, vb] at pair
  have apart := apart_of_proved facts.separation valid ne hx ht pair
    (proved_of_pairOk un vn (by rw [hw, Bool.or_true]) ordinary ua vb back)
  have h := ov_apart_of_covers apart ca cd
  simpa only [Place.overlaps, Bool.or_comm] using h

theorem notCleanup {m : Machine P} {a : Access} {e : Event} {i : Nat}
    (record : m.trace[i]? = some e) (kind : e.kind = .access a)
    (ord : OrdinaryRoot a.place.root)
    (live : ∀ o, a.place.root = .state o → ∃ ob, m.obj? o = some ob ∧ ob.live = true) :
    m.objectReleaseAt i = false := by
  have noCleanup : m.cleanupObject? a.place = none := by
    unfold Machine.cleanupObject?
    cases root : a.place.root with
    | binding | constant => rfl
    | word | frozen => rw [root] at ord; cases ord
    | state o =>
      obtain ⟨ob, look, alive⟩ := live o root
      simp [look, alive]
  cases e with
  | mk s k origin byHost =>
    change k = .access a at kind
    subst k
    rcases a with ⟨ak, p, claim, mark⟩
    change m.cleanupObject? p = none at noCleanup
    cases ak <;> cases claim <;> cases mark <;> cases byHost <;>
      simp [Machine.objectReleaseAt, record, noCleanup]

theorem privateBinding {start m : Machine P} {y : StrandId}
    {key : MemberKey} {st : Strand P} (hist : MemberHistory c env start m y key st)
    {act : ActId} (own : y <+: act.1) (name : String) :
    OutsideFootprint c env start m y (Place.binding act name) := by
  intro u v src before step after outside
  obtain ⟨same, apart⟩ := (hist.outside u v src before step after outside).2 act own
  rintro (⟨e, he, a, ha, _, overlap⟩ | ⟨act', label, root, changed⟩)
  · rw [apart e he a ha name] at overlap
    cases overlap
  · change Root.binding act name = Root.binding act' label at root
    cases root
    exact changed same

/-- A selected access in either comparison. Only the enclosing covers
and the two sibling records are needed from the other machine. The access is
at or above a place the member reaches through its redirects. -/
structure Selected (V : Views Q) (den : Denotes Q) (start m n : Machine P)
    (y : StrandId) (st : Strand P) (a : Access) : Prop where
  listed : ∀ x ∈ start.members, x ∈ n.members
  cover : EnclosingCover V den n y a
  source : (∃ p, a.place.covers (st.reached p) = true) ∨ OwnRoot y a.place.root
  localRoot : Local m y a.place
  ordinary : OrdinaryRoot a.place.root
  held : ∀ o, a.place.root = .state o → o ∈ st.reach.holding

/-- A caller's outward write paths at a particular launch. The source
instantiation fixes how the paths are substituted. Containment is
required for the opposing member, including its descendants, and
separation is checked on the outward paths themselves. -/
structure CallerLayer (bounds : MemberSite P → Frame P → List Place → Prop)
    (m : Machine P) (b : MemberSite P) (w : StrandId) (p : Place) : Prop where
  externalRoot : ¬ OwnRoot w p.root
  boundary : ∃ f ∈ b.starter.frames, ∃ writes, bounds b f writes ∧
    (∀ q ∈ writes, q.overlaps p = false) ∧
    ∀ (i : Nat) (e : Event) (d : Access), m.trace[i]? = some e → e.kind = .access d → d.writes = true →
      m.objectReleaseAt i = false → w <+: e.origin → d.place.root = p.root →
      ∃ q ∈ writes, q.covers d.place = true

/-- The reason for retaining a physical place may differ at every
enclosing launch. The left cover can be a prefix of the holder.
It need not occur in the trace. -/
structure HolderLayers (c : C) (env : Env) (V : Views Q) (den : Denotes Q)
    (bounds : MemberSite P → Frame P → List Place → Prop)
    (start m n : Machine P) (y : StrandId) (st : Strand P) (p : Place) : Prop where
  localRoot : Local m y p
  ordinary : OrdinaryRoot p.root
  held : ∀ o, p.root = .state o → o ∈ st.reach.holding
  layer : ∀ (b : MemberSite P) z w k l, b.Occurs c env m → Reaches c env b.start start →
    b.Starts z k → b.Starts w l → k.index ≠ l.index →
    (z, k) ∈ start.members → (w, l) ∈ start.members → z <+: y →
    (∃ a : Access, a.place.covers p = true ∧ (w, l) ∈ n.members ∧ AccessCovered V den n z k a ∧
      ((∃ q, a.place.covers (st.reached q) = true) ∨ OwnRoot y a.place.root)) ∨
      OwnRoot z p.root ∨ CallerLayer bounds m b w p

theorem HolderLayers.protect {start m n : Machine P} {y : StrandId} {key : MemberKey}
    {st : Strand P} {p : Place}
    {bounds : MemberSite P → Frame P → List Place → Prop} (facts : MemberFacts c env J V den T m)
    (path : OnPath c env m) (hist : MemberHistory c env start m y key st)
    (sel : HolderLayers c env V den bounds start m n y st p) :
    OutsideFootprint c env start m y p := by
  obtain ⟨_, s₀, init, first, tail, _⟩ := hist.birth
  have base := init.tail (s := .strand s₀) first
  have last := path.point m ⟨facts.reached, .refl _⟩
  have here := List.mem_of_find?_eq_some hist.current
  intro u v src before step after outside
  have reach := appendPath base before
  have rest := Reaches.step _ _ _ _ step after
  have atU := path.point u ⟨reach, rest⟩
  have move := path.step u v src reach step after
  have div := (hist.outside u v src before step after outside).1
  rintro (⟨e, he, d, hd, write, overlap⟩ | ⟨act, name, root, changed⟩)
  · have eq : d.place.root = p.root := by
      apply Classical.byContradiction
      intro ne
      rw [ov_overlaps_of_root ne] at overlap
      cases overlap
    have ord : OrdinaryRoot d.place.root := eq.symm ▸ sel.ordinary
    rcases div with ⟨x, _, context, cut⟩ |
      ⟨b, z, w, k, l, site, earlier, left, right, ne, hz, hw, above, other⟩
    · obtain ⟨t, lookup, active, same, _⟩ := hist.live u before rest
      have localD : Local m t.id d.place := by
        intro act name root
        rw [idOf lookup]
        exact sel.localRoot act name (eq.symm.trans root)
      have together := move.writes e he d hd write t (List.mem_of_find?_eq_some lookup)
        active ord localD (fun o h => by rw [same]; exact sel.held o (eq.symm.trans h))
      rw [idOf lookup] at together
      exact cut (together x (atU.contexts x context))
    · obtain ⟨origin, i, record⟩ := move.recorded e he
      have program := notCleanup record hd ord (fun o h =>
        last.live st here hist.unfinished o (sel.held o (eq.symm.trans h)))
      have keep := path.members start m base tail (.refl _)
      have actual := facts.faithful.covered i e d w l record hd program (keep _ hw)
        right.2.2.1 (by rw [origin]; exact other)
      rcases sel.layer b z w k l site earlier left right ne hz hw above with
        ⟨a, over, listed, prospect, source⟩ | own | caller
      · have apart := differentRuns facts hist (last.names st here) site left right ne hz above
          listed (keep _ hz) prospect source actual write
        exact Bool.noConfusion (overlap.symm.trans (ov_apart_of_covers apart (ov_covers_refl _) over))
      · exact notOtherRoot right left ne.symm actual (keep _ hz) (eq.symm ▸ own)
      · obtain ⟨_, _, _, _, separate, contains⟩ := caller.boundary
        obtain ⟨q, hq, over⟩ := contains i e d record hd write program (by rw [origin]; exact other) eq
        exact Bool.noConfusion (overlap.symm.trans (ov_apart_of_covers (separate q hq) over (ov_covers_refl _)))
  · have changes := move.acts act changed
    rcases div with ⟨x, _, context, cut⟩ |
      ⟨b, z, w, k, l, site, earlier, left, right, ne, hz, hw, above, other⟩
    · obtain ⟨t, lookup, active, _⟩ := hist.live u before rest
      have together := changes.2 t (List.mem_of_find?_eq_some lookup) active
        (by rw [idOf lookup]; exact sel.localRoot act name root)
      rw [idOf lookup] at together
      exact cut (together x (atU.contexts x context))
    · have owns : OwnRoot w p.root := by
        rw [root]
        exact List.isPrefixOf_iff_prefix.mpr (ov_prefix_trans other changes.1)
      rcases sel.layer b z w k l site earlier left right ne hz hw above with
        ⟨a, over, listed, cov, _⟩ | own | caller
      · exact notOtherRoot left right ne cov listed ((ov_covers_iff.mp over).1 ▸ owns)
      · exact differentRoots left right ne _ own owns
      · exact caller.externalRoot owns

theorem protect {start m n : Machine P} {y : StrandId} {key : MemberKey}
    {st : Strand P} {a : Access} (facts : MemberFacts c env J V den T m)
    (path : OnPath c env m) (hist : MemberHistory c env start m y key st)
    (sel : Selected V den start m n y st a) :
    OutsideFootprint c env start m y a.place := by
  apply HolderLayers.protect (n := n) (bounds := fun _ _ _ => False) facts path hist
  refine ⟨sel.localRoot, sel.ordinary, sel.held, ?_⟩
  intro b z w k l _ _ left _ _ hz hw above
  exact .inl ⟨a, ov_covers_refl _, sel.listed _ hw,
    sel.cover z k (sel.listed _ hz) left.2.2.1 above, sel.source⟩

/-- A saved operand is selected before the call or scope exit. Its reach
is unchanged while this member remains unfinished. -/
theorem selectedSource {start m n next : Machine P} {y : StrandId}
    {key : MemberKey} {st t : Strand P} {a : Access}
    (path : OnPath c env m) (hist : MemberHistory c env start m y key st)
    (control : MemberControl m n st t)
    (source : MemberRowPlace c m n next t a ∨ MemberSavedPlace c env start m y t a) :
    ((∃ p, a.place = st.reached p) ∨ OwnRoot y a.place.root) ∧ Local m y a.place := by
  obtain ⟨_, s₀, init, first, tail, _⟩ := hist.birth
  have last := path.point m ⟨appendPath (init.tail (s := .strand s₀) first) tail, .refl _⟩
  have here := List.mem_of_find?_eq_some hist.current
  rcases source with row | saved
  · obtain ⟨f, fs, _, _, _, frames, _, _, place⟩ := row
    have member : f ∈ st.frames := by rw [control.1, frames]; exact List.mem_cons_self
    have reached : ∀ p, t.reached p = st.reached p := by
      intro p
      unfold Strand.reached
      rw [control.2.2.1]
    have localAt := last.selected st here f member
    rw [idOf hist.current, control.2.2.1] at localAt
    rcases place with ⟨p, _, _, eq, loc, _⟩ | ⟨p, _, eq, loc, _⟩ |
      ⟨kind, _, _, _, _, _, root, _⟩
    · exact ⟨.inl ⟨p, eq.trans (reached p)⟩, localAt _ loc⟩
    · rw [eq, reached]
      refine ⟨.inl ⟨p, rfl⟩, ?_⟩
      have redir := last.redirect st here
      rw [idOf hist.current] at redir
      exact redir p (localAt p loc)
    · obtain ⟨act, pre⟩ := last.frames st here f member
      rw [idOf hist.current] at pre
      rw [root]
      constructor
      · right
        cases kind <;> exact List.isPrefixOf_iff_prefix.mpr pre
      · intro act name eq
        cases kind <;> cases eq
  · obtain ⟨u, r, f, fs, _, _, _, p, before, ⟨reach, v, step, rest⟩, lookup, frames,
      _, _, _, loc, eq, _⟩ := saved
    have tail := Reaches.step _ _ _ (.strand y) step rest
    obtain ⟨t', found, _, same, _⟩ := hist.live u before tail
    have identical := Option.some.inj (found.symm.trans lookup)
    subst t'
    have prior := path.point u ⟨reach, tail⟩
    have mem := List.mem_of_find?_eq_some lookup
    have localAt := prior.selected r mem f (by rw [frames]; exact List.mem_cons_self) p loc
    have dest := prior.redirect r mem p localAt
    rw [idOf lookup] at dest
    rw [eq]
    exact ⟨.inl ⟨p, by unfold Strand.reached; rw [same]⟩, dest⟩

private theorem ordinary {m start n : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    (facts : MemberFacts c env J V den T m) (path : OnPath c env m)
    (hist : MemberHistory c env start m y k st) (pos : MemberPosition c env m y k st start n)
    (sources : MemberSources c env V den start m n y)
    (p : Place) (need : MemberNeeds c env n y p) (ord : OrdinaryRoot p.root) :
    OutsideFootprint c env start m y p := by
  obtain ⟨t, lookup, control, _⟩ := pos.control
  obtain ⟨r, found, cases'⟩ := sources p need
  have eq := Option.some.inj (found.symm.trans lookup)
  subst r
  rcases cases' with ⟨f, fs, name, frames, rfl⟩ |
    ⟨next, _, ⟨act, name, rfl, own, _⟩ | ⟨_, _, a, _, rfl, listed, cover, source⟩⟩
  · obtain ⟨_, _, _, _, tail, _⟩ := hist.birth
    obtain ⟨r, h, _, _, acts, _⟩ := hist.live m tail (.refl _)
    have heq := Option.some.inj (h.symm.trans hist.current)
    subst r
    exact privateBinding hist (acts f (by rw [control.1, frames]; exact List.mem_cons_self)).1 name
  · exact privateBinding hist own name
  · obtain ⟨src, loc⟩ := selectedSource path hist control source
    refine protect facts path hist (a := a) (n := next)
      ⟨listed, cover, src.imp (fun ⟨q, h⟩ => ⟨q, h ▸ ov_covers_refl _⟩) id, loc, ord, ?_⟩
    intro o root
    obtain ⟨r, h, storage, _⟩ := need
    have heq := Option.some.inj (h.symm.trans lookup)
    subst r
    rw [control.2.2.1]
    unfold MemberStorage at storage
    rw [root] at storage
    exact storage

private theorem reductionWrite (cl : CellPart) (st : Strand P) :
    ({ kind := .write, place := st.reached cl.cell } : Access) ∈ cl.reductionAccesses st.reach := by
  cases family : cl.family <;> simp [CellPart.reductionAccesses, Strand.reached, family]

/-- Even if no child contributes, the launch specifies the target of
the possible write. This also protects the old value an operation reads. -/
theorem pendingFromBirth {m start n : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
    (facts : MemberFacts c env J V den T m) (path : OnPath c env m)
    (hist : MemberHistory c env start m y k st) (b : MemberSite P) (ids : List StrandId)
    (wait : MemberWaiting c env m y k st b ids n) (through : Reaches c env start b.before)
    (targets : b.Targets c env V den T) (cl : CellPart) (mem : b.Uses c env cl) :
    OutsideFootprint c env start m y (b.starter.reached cl.cell) := by
  obtain ⟨_, paused⟩ := wait.paused
  obtain ⟨before, present, _, _, ⟨fs, frames⟩, _, _, step, after⟩ := wait.launch
  have tail := Reaches.step _ _ _ (.strand _) step after
  have pt := path.point b.before ⟨before, tail⟩
  have starter := List.mem_of_find?_eq_some present
  have frame : b.frame ∈ b.starter.frames := by rw [frames]; exact List.mem_cons_self
  have above := (pt.frames _ starter _ frame).2
  rw [paused.id] at above
  obtain ⟨t, found, _, same, _⟩ := hist.live b.before through tail
  have eq := Option.some.inj (found.symm.trans paused.strand)
  subst t
  let a : Access := { kind := .write, place := b.starter.reached cl.cell }
  obtain ⟨loc, valid, covered⟩ := (targets.2 cl mem).2 a (reductionWrite cl _)
  have admit : a.admitted b.starter.writes = true := (Bool.and_eq_true_iff.mp valid).2
  have ord : OrdinaryRoot a.place.root := by
    cases root : a.place.root <;> simp [OrdinaryRoot] <;>
      simp [Access.admitted, root, show a.kind = .write from rfl, show a.claim = false from rfl] at admit
  have held : ∀ o, a.place.root = .state o → o ∈ st.reach.holding := by
    intro o root
    rw [← same]
    simp [Access.admitted, root, Strand.writes, StrandReach.writeHolding] at admit
    exact List.mem_of_mem_take admit.2
  have localAt := pt.selected _ starter _ frame _ loc
  rw [paused.id] at localAt
  obtain ⟨_, s₀, init, first, _⟩ := hist.birth
  have sel : Selected V den start m b.before y st a :=
    ⟨path.members _ _ (init.tail (s := .strand s₀) first) through tail,
      fun z key hz taken pre => covered z key hz taken (ov_prefix_trans pre above),
      .inl ⟨cl.cell, by
        have eq : b.starter.reached cl.cell = st.reached cl.cell := by unfold Strand.reached; rw [same]
        rw [← eq]
        exact ov_covers_refl _⟩,
      localAt, ord, held⟩
  exact protect facts path hist sel

end Kernel.Ordinary

namespace Kernel

open Ordinary in
theorem memberOrdinaryPlaces : MemberOrdinaryPlaces := by
  intro C P Q _ c env J V den T m facts y k st start hist
  have path := onPath facts (advances facts hist.running)
  refine ⟨fun _ pos src => ordinary facts path hist pos src, ?_⟩
  intro b ids n wait through targets cl mem u v src pre move post outside
  have step := wait.launch.2.2.2.2.2.2.2.1
  exact pendingFromBirth facts path hist b ids wait through targets cl mem
    u v src (appendPath (through.tail (s := .strand _) step) pre) move post outside

end Kernel
