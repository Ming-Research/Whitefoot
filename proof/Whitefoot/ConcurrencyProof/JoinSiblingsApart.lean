module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.JoinInputs
public import Whitefoot.ConcurrencyProof.MemberObjectPlaces
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.ConcurrencyProof.MemberPlaceSources
public import Whitefoot.OwnProofs.Overlap

/-! # Earlier siblings apart from a later child's inputs (#1598)

The shared statement is `MemberJoinSiblingsApart` in
`ConcurrencyLemmas.lean`, a premise of `memberJoinInputs_of` in
`JoinInputs.lean`.

A sibling `z'` run alone from the actual launch makes events whose places
`z`'s inputs must avoid. An event is either an access of the run (not an
object's cleanup), which `ChildSources` places, or an object's cleanup,
which releases only state the starter does not hold, or a change of
activation, which is below `z'`. Two external accesses with a common root
and at least one write are covered by the views of the two members, whose places
`SeparationSound` keeps apart where the pair judgment permits the site; a
word one member reads to find a place is apart from what the other writes
(`PositionReadsApart`).
Only the one pair of accumulating accesses of one cell is left to the cell
itself; `ChildSources.cells` keeps `z`'s accesses outside its own storage
off the cells.
-/

@[expose] public section


namespace Kernel

namespace JoinSiblingsApart

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {m : Machine P}

/-- Two different children of one origin are not prefixes of one another. -/
theorem not_prefix {z z' o : StrandId} {a a' : Nat} (hz : z = o ++ [a]) (hz' : z' = o ++ [a'])
    (ne : z ≠ z') : ¬ z' <+: z := by
  rintro ⟨t, h⟩
  subst hz hz'
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_cancel_left_eq,
    List.cons.injEq] at h
  exact ne (by rw [h.1])

/-- An event of the steps from one machine to another is recorded at an
index of the later trace from the earlier trace's length on. -/
theorem mem_stepEvents {m m' : Machine P} {e : Event} (h : e ∈ stepEvents m m') :
    ∃ i, m.trace.size ≤ i ∧ m'.trace[i]? = some e := by
  unfold stepEvents at h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  refine ⟨m.trace.size + j, Nat.le_add_right _ _, ?_⟩
  rw [List.getElem?_drop] at hj
  simpa only [Array.getElem?_toList] using hj

/-- An object's cleanup access is to the root of an object: a state, a
frozen value or a word. -/
theorem release_root {u : Machine P} {i : Nat} {e : Event} {d : Access}
    (record : u.trace[i]? = some e) (kind : e.kind = .access d)
    (rel : u.objectReleaseAt i = true) :
    (∃ o, d.place.root = .state o) ∨ ¬ OrdinaryRoot d.place.root := by
  cases root : d.place.root with
  | state o => exact .inl ⟨o, rfl⟩
  | frozen o => exact .inr fun h => h
  | word o => exact .inr fun h => h
  | binding act name =>
    exfalso
    have no := Ordinary.notCleanup record kind (by rw [root]; trivial)
      (fun o h => by rw [root] at h; cases h)
    rw [rel] at no
    cases no
  | constant n =>
    exfalso
    have no := Ordinary.notCleanup record kind (by rw [root]; trivial)
      (fun o h => by rw [root] at h; cases h)
    rw [rel] at no
    cases no

/-- The member's obligations are proved when its site's view is unbarred. -/
theorem provedAt {b : MemberSite P} {z : StrandId} {k : MemberKey}
    (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (launch : b.Occurs c env m) (starts : b.Starts z k) :
    J.obligations ((V k.origin k.site).member k.index) = .proved := by
  have unbarred := MemberSite.unbarred launch sites permitted starts.2.2.2.1
  rw [starts.2.1, starts.1]
  cases h : J.obligations ((V b.frame.origin (b.before.counts b.frame.origin).sites).member
      k.index) <;> first | rfl | simp [Member.barred, h] at unbarred

/-- What the launch row and the site's view give of a direct child's key:
the pair judgment permits the site's members, its cells are those the row
lists, and a view access of a cell denotes places the cell stands for. -/
theorem siteFactsOfFit {b : MemberSite P} {z : StrandId} {k : MemberKey}
    (sites : LaunchesFitIn c J V den env m) (permitted : PermittedChoice J V env)
    (launch : b.Occurs c env m) (left : b.Starts z k) :
    (V k.origin k.site).fitsLaunch true b.entries.length = true ∧
    (V k.origin k.site).permits J = true ∧
    (∀ i, ((V k.origin k.site).acc J i).isSome = decide (i < b.cells.length)) ∧
    ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl → ∀ (j : Nat) (u : FootAccess Q),
      u ∈ ((V k.origin k.site).member j).accesses → u.use.cell? = some i →
      ∃ q, u.place = some q ∧ cl.NamedBy (den k.origin k.site) j q := by
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, taken, step, rest⟩ := launch
  have valid := sites b.before b.starter b.frame fs b.store evs b.entries
    b.cells b.next ⟨path, .step _ _ _ (.strand _) step rest⟩ (List.mem_of_find?_eq_some present)
    mode pending frames row
  have fits := valid.1
  rw [taken] at fits
  have ok := permitted _ _ taken
  rw [left.2.1, left.1]
  exact ⟨fits, ok, valid.2.1, fun i cl look j u mem use => (valid.2.2 i cl look).2 j u mem use⟩

theorem siteFacts {b : MemberSite P} {z : StrandId} {k : MemberKey}
    (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (launch : b.Occurs c env m) (left : b.Starts z k) :
    (V k.origin k.site).fitsLaunch true b.entries.length = true ∧
    (V k.origin k.site).permits J = true ∧
    (∀ i, ((V k.origin k.site).acc J i).isSome = decide (i < b.cells.length)) ∧
    ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl → ∀ (j : Nat) (u : FootAccess Q),
      u ∈ ((V k.origin k.site).member j).accesses → u.use.cell? = some i →
      ∃ q, u.place = some q ∧ cl.NamedBy (den k.origin k.site) j q :=
  siteFactsOfFit sites.1 permitted launch left

/-- An access of a direct child's solo run, made by the child, is covered
by the views of the child's site and of the sites that enclose it. -/
theorem childCover {b : MemberSite P} {z : StrandId} {k : MemberKey} {u : Machine P}
    (facts : MemberFacts c env J V den T m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    (birth : MemberStart c env m z k b.start)
    (run : StepsAlone c env.solo z (fun _ => True) b.start u)
    {i : Nat} {e : Event} {a : Access} (record : u.trace[i]? = some e) (origin : z <+: e.origin)
    (kind : e.kind = .access a) (rel : u.objectReleaseAt i = false) :
    EnclosingCover V den u z a := by
  have sound := facts.obligations z k b.start birth
    (provedAt facts.faithful.sites facts.permitted launch starts) u run
  exact sound.2.2.2.1 i e a record origin kind rel

/-- An access of a direct child's solo run, made by the child, is covered
by the child's own view. -/
theorem coverAt {b : MemberSite P} {z : StrandId} {k : MemberKey} {u : Machine P}
    (facts : MemberFacts c env J V den T m) (launch : b.Occurs c env m) (starts : b.Starts z k)
    (birth : MemberStart c env m z k b.start)
    (run : StepsAlone c env.solo z (fun _ => True) b.start u)
    (members : ∀ x ∈ b.start.members, x ∈ u.members)
    {i : Nat} {e : Event} {a : Access} (record : u.trace[i]? = some e) (origin : z <+: e.origin)
    (kind : e.kind = .access a) (rel : u.objectReleaseAt i = false) :
    AccessCovered V den u z k a := by
  have born : (z, k) ∈ b.start.members := by
    obtain ⟨_, _, _, _, _, _, born, _⟩ := birth
    exact born
  have cover := childCover facts launch starts birth run record origin kind rel
  exact cover z k (members _ born) starts.2.2.1 ⟨[], List.append_nil z⟩

/-- Two accesses of two different direct children, one of them a write, are
apart where they are no pair of accumulating accesses of one cell: the views
of the two members cover them, and the places of those views are apart where
the site's pair judgment permits it. One of them may be covered as a read of
a word that says where a place of its view is; the other is then the write,
and `word_of_pair` separates the two. Of the first access, the last premise is
asked only outside its member's own storage. The first access is outside frozen values, where the views may meet. -/
theorem viewsApart {b : MemberSite P} {z w : StrandId} {k l : MemberKey} {n n' : Machine P}
    {a d : Access} (separation : SeparationSound J V den) (positions : PositionReadsApart J V den)
    (sites : SitesFaithfulIn c J V den env m) (permitted : PermittedChoice J V env)
    (launch : b.Occurs c env m)
    (left : b.Starts z k) (right : b.Starts w l) (ne : k.index ≠ l.index)
    (memberR : (w, l) ∈ n.members) (memberL : (z, k) ∈ n'.members)
    (covA : AccessCovered V den n z k a) (covD : AccessCovered V den n' w l d)
    (writing : a.writes = true ∨ d.writes = true)
    (noPair : ¬ OwnRoot z a.place.root → ∀ cl ∈ b.cells,
      ¬ (cl.places.covers a.place = true ∧ cl.places.covers d.place = true))
    (plain : a.place.root.isFrozen = false) : d.place.overlaps a.place = false := by
  by_cases root : d.place.root = a.place.root
  case neg => exact ov_overlaps_of_root root
  have notRight := Ordinary.notOtherRoot left right ne covA memberR
  have notLeft := Ordinary.notOtherRoot right left ne.symm covD memberL
  rw [root] at notLeft
  rw [← root] at notRight
  have writable : a.place.root.immutableB = false := by
    rcases writing with wa | wd
    · exact covA.notImmutable notLeft wa
    · rw [← root]
      exact covD.notImmutable notRight wd
  obtain ⟨u1, hu1, un, uw, uc⟩ := covA.listed notLeft writable
  obtain ⟨v1, hv1, vn, vw, vc⟩ := covD.listed notRight (by rw [root]; exact writable)
  obtain ⟨fits, ok, accSome, cellsDen⟩ := siteFacts sites permitted launch left
  obtain ⟨sep, valid, pairs, backs⟩ := Ordinary.permittedPairs _ fits ok left.2.2.2.1 right.2.2.2.1 ne
  obtain ⟨origin, index⟩ := Ordinary.sameView left right
  rw [origin, index] at hv1 vc
  have pair := pairs u1 hu1 v1 hv1
  have back := backs u1 hu1 v1 hv1
  have hw : (u1.use.writes || v1.use.writes) = true :=
    Bool.or_eq_true_iff.mpr (writing.imp uw vw)
  have shared := Ordinary.sharedCell accSome (fun i cl look => cellsDen i cl look k.index u1 hu1)
    (fun i cl look => cellsDen i cl look l.index v1 hv1)
  obtain ⟨⟨q, hq⟩, r, hr⟩ := Ordinary.placesNamed un vn hw shared pair
  suffices h : a.place.overlaps d.place = false by
    simpa only [Place.overlaps, Bool.or_comm] using h
  rcases uc with unknown | ⟨q', x, hq', hx, ca⟩ | ⟨ra, q', w', hq', hx, ca, stands⟩
  · simp [hq] at unknown
  · cases Option.some.inj (hq'.symm.trans hq)
    rcases vc with unknown | ⟨r', t, hr', ht, cd⟩ | ⟨rd, r', w', hr', ht, cd, stands⟩
    · simp [hr] at unknown
    · cases Option.some.inj (hr'.symm.trans hr)
      cases both : accumulatingPair ((V k.origin k.site).acc J) u1.use v1.use with
      | true =>
        obtain ⟨cl, mem, _, _, ⟨_, e, chosenA⟩, _, e', chosenD⟩ := shared both
        cases Option.some.inj (e.symm.trans hq)
        cases Option.some.inj (e'.symm.trans hr)
        obtain ⟨_, partA⟩ := chosenA.parts x hx
        obtain ⟨_, partD⟩ := chosenD.parts t ht
        exact (noPair notLeft cl mem ⟨(CellPlaces.covers_iff _ _).mpr ⟨x, _, partA, ca⟩,
          (CellPlaces.covers_iff _ _).mpr ⟨t, _, partD, cd⟩⟩).elim
      | false =>
        have proved : sep q r = .proved := by
          simpa [pairOk, un, vn, hw, both, hq, hr] using pair
        exact ov_unfrozen plain (ov_clear_covers (apart_of_proved separation valid ne hx ht proved
          (proved_of_pairOk un vn hw both hq hr back)) ca cd)
    · -- The second reads a word; the first writes.
      cases Option.some.inj (hr'.symm.trans hr)
      have wa : a.writes = true := writing.resolve_right (by simp [rd])
      have h := word_of_pair positions valid ne.symm hu1 vn un hr hq (uw wa) ht hx (fun both => by
        rw [accumulatingPair_comm] at both
        obtain ⟨_, _, _, use, ⟨_, e, chosenA⟩, _, e', chosenD⟩ := shared both
        cases Option.some.inj (e.symm.trans hq)
        cases Option.some.inj (e'.symm.trans hr)
        obtain ⟨t, there, found⟩ := stands.resolve_left use
        obtain ⟨_, part⟩ := chosenA.parts x hx
        exact chosenD.words t _ there found _ _ part) back pair
      have h := ov_unfrozen_right plain (ov_clear_covers h cd ca)
      simpa only [Place.overlaps, Bool.or_comm] using h
  · -- The first reads a word; the second writes.
    cases Option.some.inj (hq'.symm.trans hq)
    have wd : d.writes = true := writing.resolve_left (by simp [ra])
    rcases vc with unknown | ⟨r', t, hr', ht, cd⟩ | ⟨rd, _⟩
    · simp [hr] at unknown
    · cases Option.some.inj (hr'.symm.trans hr)
      have h := word_of_pair positions valid ne hv1 un vn hq hr (vw wd) hx ht (fun both => by
        obtain ⟨_, _, use, _, ⟨_, e, chosenA⟩, _, e', chosenD⟩ := shared both
        cases Option.some.inj (e.symm.trans hq)
        cases Option.some.inj (e'.symm.trans hr)
        obtain ⟨x, there, found⟩ := stands.resolve_left use
        obtain ⟨_, part⟩ := chosenD.parts t ht
        exact chosenA.words x _ there found _ _ part) pair back
      exact ov_unfrozen_right ((congrArg Root.isFrozen root).trans plain) (ov_clear_covers h ca cd)
    · rw [wd] at rd
      cases rd

/-- `viewsApart` for a write of the second member, where the first access
avoids the cells outside its member's own storage. -/
theorem pairApart {b : MemberSite P} {z w : StrandId} {k l : MemberKey} {n n' : Machine P}
    {a d : Access} (facts : MemberFacts c env J V den T m) (launch : b.Occurs c env m)
    (left : b.Starts z k) (right : b.Starts w l) (ne : k.index ≠ l.index)
    (memberR : (w, l) ∈ n.members) (memberL : (z, k) ∈ n'.members)
    (covA : AccessCovered V den n z k a) (covD : AccessCovered V den n' w l d)
    (writing : d.writes = true)
    (noCell : ¬ OwnRoot z a.place.root → ∀ cl ∈ b.cells, cl.places.covers a.place ≠ true)
    (plain : a.place.root.isFrozen = false) : d.place.overlaps a.place = false :=
  viewsApart facts.separation facts.faithful.positions facts.faithful.sites facts.permitted launch left right ne memberR
    memberL covA covD (.inr writing) (fun own cl mem both => noCell own cl mem both.1) plain

/-- Every change of an activation outside a child's subtree is kept along
the child's run alone from the launch. -/
theorem actsAlong {b : MemberSite P} {y : StrandId} {k : MemberKey}
    (occ : b.Occurs c env m) (starts : b.Starts y k)
    (origins : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → y <+: u.originOf y)
    (rows : ∀ u, StepsAlone c env.solo y (fun _ => True) b.start u → SoloRow c env u y) :
    ∀ x v, StepsAlone c env.solo y (fun _ => True) x v →
      StepsAlone c env.solo y (fun _ => True) b.start x →
      ∀ i : ActId, ¬ y <+: i.1 → (i ∈ x.store.acts ↔ i ∈ v.store.acts) := by
  intro x v run
  induction run with
  | refl => intro _ i _; exact Iff.rfl
  | step a d w _ step _ ih =>
    intro pre i hi
    exact (PlaceSource.soloActivations occ starts origins rows pre step i hi).trans
      (ih (pre.trans (.step _ _ _ trivial step (.refl _))) i hi)

end JoinSiblingsApart

open JoinSiblingsApart in
/-- #1598. -/
theorem memberJoinSiblingsApart : MemberJoinSiblingsApart := by
  intro sources C P Q _ c env J V den T m y k st b ids n start after next t ctx z hz z' hz' ne
    child key u child' key' u' pos pos'
  have src := sources C P Q c env J V den T m y k st b ids n start after next t ctx
  have srcZ := src z hz child key u pos
  have srcZ' := src z' hz' child' key' u' pos'
  have facts := ctx.facts
  have wait := ctx.ready.wait
  have launch := wait.launch
  -- The keys the available record gives the two children: the run alone
  -- from the launch does not depend on the key that names its position.
  obtain ⟨_, key0, _, _, _, fresh0, pos0, _⟩ := ctx.available.children z hz
  obtain ⟨_, key1, _, _, _, fresh1, pos1, _⟩ := ctx.available.children z' hz'
  have born0 : (z, key0) ∈ b.start.members := by
    obtain ⟨_, _, _, _, _, _, born, _⟩ := pos0.birth
    exact born
  have born1 : (z', key1) ∈ b.start.members := by
    obtain ⟨_, _, _, _, _, _, born, _⟩ := pos1.birth
    exact born
  have starts0 : b.Starts z key0 := JoinProtection.startsAt wait born0 fresh0
  have starts1 : b.Starts z' key1 := JoinProtection.startsAt wait born1 fresh1
  have eqz : z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + key0.index] := by
    have h := starts0.2.2.2.2.1
    rwa [starts0.1] at h
  have eqz' : z' = b.frame.origin ++ [(b.before.counts b.frame.origin).started + key1.index] := by
    have h := starts1.2.2.2.2.1
    rwa [starts1.1] at h
  have idx : key0.index ≠ key1.index := by
    intro h
    apply ne
    rw [eqz, eqz', h]
  have nopre : ¬ z' <+: z := not_prefix eqz eqz' ne
  have reach : Reaches c env (Machine.start c) b.start := by
    obtain ⟨before, _, _, _, _, _, _, taken, _⟩ := launch
    exact before.tail (s := .strand b.starter.id) taken
  have sound1 := facts.obligations z' key1 b.start pos1.birth
    (provedAt facts.faithful.sites facts.permitted launch starts1)
  have acts' := actsAlong launch starts1
    (fun w path => ObjectPlaces.originAlong reach path.reaches z')
    (fun w path => (sound1 w path).2.1) b.start u' pos'.alone (.refl _)
  unfold SiblingApart
  refine ⟨?_, ?_⟩
  · -- The child's argument bindings.
    intro name _ foot
    rcases foot with ⟨e', he', d, hk, hw, hov⟩ | ⟨act, name', hroot, hchg⟩
    · obtain ⟨i', hge', hi'⟩ := mem_stepEvents he'
      have same : d.place.root = (Place.binding (z, 0) name).root :=
        Classical.byContradiction fun hne => by
          rw [ov_overlaps_of_root hne] at hov
          cases hov
      have same' : d.place.root = Root.binding (z, 0) name := same
      have ordD : OrdinaryRoot d.place.root := by rw [same']; trivial
      have rel : u'.objectReleaseAt i' = false :=
        Ordinary.notCleanup hi' hk ordD (fun o h => by rw [same'] at h; cases h)
      have owns := srcZ'.siblings d ⟨i', e', hge', hi', hk, rel⟩ ordD z hz ne
      exact owns (by rw [same']; exact JoinInputs.ownBinding z 0 name)
    · have h2 : Root.binding (z, 0) name = Root.binding act name' := hroot
      have actEq : (z, 0) = act := (Root.binding.inj h2).1
      rw [← actEq] at hchg
      exact hchg (acts' (z, 0) nopre)
  · -- The child's accesses outside its own copies.
    intro a ha foot
    obtain ⟨⟨i, e, hge, hi, hka, hra⟩, ord, _⟩ := ha
    have accA : ChildAccess b u a := ⟨i, e, hge, hi, hka, hra⟩
    have covA := coverAt facts launch starts0 pos0.birth pos.alone srcZ.members hi
      (srcZ.origin i e hge hi) hka hra
    rcases foot with ⟨e', he', d, hk, hw, hov⟩ | ⟨act, name', hroot, hchg⟩
    · obtain ⟨i', hge', hi'⟩ := mem_stepEvents he'
      have same : d.place.root = a.place.root :=
        Classical.byContradiction fun hne => by
          rw [ov_overlaps_of_root hne] at hov
          cases hov
      cases hrel : u'.objectReleaseAt i' with
      | false =>
        have covD := coverAt facts launch starts1 pos1.birth pos'.alone srcZ'.members hi'
          (srcZ'.origin i' e' hge' hi') hk hrel
        have apart := pairApart facts launch starts0 starts1 idx (srcZ.members _ born1)
          (srcZ'.members _ born0) covA covD hw (srcZ.cells a accA ord) ord.not_frozen
        rw [apart] at hov
        cases hov
      | true =>
        rcases release_root hi' hk hrel with ⟨o, hso⟩ | notOrd
        · have hsa : a.place.root = Root.state o := by rw [← same]; exact hso
          obtain ⟨notHeld, born'⟩ := srcZ'.kept i' e' d hge' hi' hk hrel o hso
          rcases srcZ.held a accA o hsa with held | ⟨mine, atLaunch⟩
          · exact notHeld held
          · have lenEq : z.length = z'.length := by rw [eqz, eqz']; simp
            exact ne (Lineage.equal (Lineage.shorter mine (born' atLaunch) (by omega))
              (by omega))
        · exact notOrd (by rw [same]; exact ord)
    · obtain ⟨o, j⟩ := act
      have hpre : z' <+: o := Classical.byContradiction fun hn => hchg (acts' (o, j) hn)
      have noOwn := Ordinary.notOtherRoot starts0 starts1 idx covA (srcZ.members _ born1)
      rw [hroot] at noOwn
      apply noOwn
      show z'.isPrefixOf o = true
      exact List.isPrefixOf_iff_prefix.mpr hpre

end Kernel
