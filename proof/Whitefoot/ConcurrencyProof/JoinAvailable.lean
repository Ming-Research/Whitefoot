import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.StrandSteps
import Whitefoot.ConcurrencyProof.CopyEntries
import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.JoinWrites
import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
import Whitefoot.ConcurrencyProof.MemberObjectPlaces
import Whitefoot.ConcurrencyProof.MemberPlaceSources
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowNext
import Whitefoot.ConcurrencyProof.MemberLineage
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.OwnProofs.Strands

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

private theorem reverse {s t : Store} (h : PlaceAgrees s t p) : PlaceAgrees t s p :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

private theorem atPlace {s t : Store} (a : PlaceAgrees s t p) : s.get? p = t.get? p :=
  a.2 _ (ov_covers_refl _)

private theorem defined {s t : Store} {a : Access} {hs : List ObjId}
    (h : PlaceAgrees s t a.place) (d : a.defined t hs = true) : a.defined s hs = true := by
  simpa only [Access.defined, Store.holds, h.1, atPlace h] using d

private theorem bindApart {act : ActId} (s : Store) (args : List (String × Held))
    (apart : ∀ name, p.root ≠ .binding act name) : PlaceAgrees (bindArgs s act args) s p := by
  refine PlaceFrame.by_root ?_ (PlaceFrame.bind_root _ _ _ _ apart)
  have acts := PlaceFrame.bind_acts s act args
  cases hp : p.root with
  | binding a name =>
    have ne : act ≠ a := fun eq => apart name (eq.symm ▸ hp)
    simp [Store.rootExists, acts, Ne.symm ne]
  | _ => rfl

private theorem reserved (z : StrandId) (i : Nat) : (copyPlace (z, 0) i).outsideCopies = false := by
  have h : (copyName i).startsWith copyPrefix = true := by
    rw [copyName, String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  simp [copyPlace, Place.binding, Place.outsideCopies, h]

private theorem differentRoots {q : Place} (plain : p.outsideCopies = true)
    (copy : q.outsideCopies = false) : p.root ≠ q.root := by
  intro e
  unfold Place.outsideCopies at plain copy
  rw [e, copy] at plain
  contradiction

private structure Redirects (r : List (CellPlaces × Place)) : Prop where
  copies : ∀ x ∈ r, x.2.outsideCopies = false ∧ x.2.path = []
  unique : ∀ x ∈ r, ∀ t ∈ r, x.2.root = t.2.root → x.1 = t.1

/-- The copy roots name the member that owns their activation. This
property persists when an inner member extends the redirect list. -/
private def CopyRoots (s : StrandId) (r : List (CellPlaces × Place)) : Prop :=
  ∀ x ∈ r, ∃ z i, z <+: s ∧ x.2 = copyPlace (z, 0) i

private def layer (z : StrandId) (cells : List Cell) : List (CellPlaces × Place) :=
  ((List.range cells.length).zip cells).map fun (i, cl) => (cl.places, copyPlace (z, 0) i)

private theorem inLayer {z : StrandId} {cells : List Cell} {x : CellPlaces × Place} :
    x ∈ layer z cells ↔ ∃ i : Nat, ∃ hi : i < cells.length,
      x = (cells[i].places, copyPlace (z, 0) i) := by
  unfold layer
  constructor
  · intro h
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
    have bound : i < cells.length := by simpa using hi
    exact ⟨i, bound, by simpa using eq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩

private theorem layerMaps {z : StrandId} {cells : List Cell} {cl : Cell} (h : cl ∈ cells) :
    ∃ dest, (cl.places, dest) ∈ layer z cells := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨_, inLayer.mpr ⟨i, hi, rfl⟩⟩

private theorem copyRootEq {x z : StrandId} {i j : Nat}
    (h : (copyPlace (x, 0) i).root = (copyPlace (z, 0) j).root) : x = z ∧ i = j := by
  obtain ⟨acts, names⟩ := Root.binding.inj h
  exact ⟨(Prod.mk.inj acts).1, Nat.repr_inj.mp ((String.append_right_inj copyPrefix).mp names)⟩

private theorem notAbove {s z : StrandId} {r : List (CellPlaces × Place)}
    (roots : CopyRoots s r) (new : ¬ z <+: s) {x : CellPlaces × Place} (hx : x ∈ r) (i : Nat) :
    x.2.root ≠ (copyPlace (z, 0) i).root := by
  obtain ⟨w, j, pre, hw⟩ := roots _ hx
  rw [hw]
  intro eq
  exact new ((copyRootEq eq).1 ▸ pre)

private theorem extendCopies {s z : StrandId} {r : List (CellPlaces × Place)}
    (ok : Redirects r) (roots : CopyRoots s r) (below : s <+: z) (new : ¬ z <+: s)
    (cells : List Cell) : Redirects (layer z cells ++ r) ∧ CopyRoots z (layer z cells ++ r) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, _, rfl⟩ := inLayer.mp head
      exact ⟨reserved _ _, rfl⟩
    · exact ok.copies x tail
  · intro x hx t ht eq
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, hi, rfl⟩ := inLayer.mp head
      rcases List.mem_append.mp ht with first | last
      · obtain ⟨j, hj, rfl⟩ := inLayer.mp first
        obtain rfl := (copyRootEq eq).2
        rfl
      · exact (notAbove roots new last i eq.symm).elim
    · rcases List.mem_append.mp ht with first | last
      · obtain ⟨j, hj, rfl⟩ := inLayer.mp first
        exact (notAbove roots new tail j eq).elim
      · exact ok.unique x tail t last eq
  · intro x hx
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, _, rfl⟩ := inLayer.mp head
      exact ⟨z, i, ⟨[], List.append_nil _⟩, rfl⟩
    · obtain ⟨w, j, pre, eq⟩ := roots _ tail
      exact ⟨w, j, ov_prefix_trans pre below, eq⟩

/-- A descendant of a direct child has a prefix of redirects owned
by that child's branch, followed by the starter's redirects. -/
private def Inherits (z : StrandId) (cells : List Cell) (outer inner : List (CellPlaces × Place)) : Prop :=
  ∃ front, inner = front ++ outer ∧
    (∀ cl ∈ cells, ∃ dest, (cl.places, dest) ∈ front) ∧
    ∀ x ∈ front, OwnRoot z x.2.root

private theorem Inherits.first (z : StrandId) (cells : List Cell) (outer : List (CellPlaces × Place)) :
    Inherits z cells outer (layer z cells ++ outer) := by
  refine ⟨_, rfl, fun _ h => layerMaps h, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := inLayer.mp hx
  exact List.isPrefixOf_iff_prefix.mpr ⟨[], List.append_nil _⟩

private theorem Inherits.extend {z w : StrandId} {cells : List Cell}
    {outer inner : List (CellPlaces × Place)} (a : Inherits z cells outer inner) (pre : z <+: w)
    (more : List Cell) : Inherits z cells outer (layer w more ++ inner) := by
  obtain ⟨front, rfl, maps, roots⟩ := a
  refine ⟨layer w more ++ front, (List.append_assoc ..).symm, ?_, ?_⟩
  · intro cl hc
    obtain ⟨d, hd⟩ := maps _ hc
    exact ⟨d, List.mem_append_right _ hd⟩
  · intro x hx
    rcases List.mem_append.mp hx with head | tail
    · obtain ⟨i, _, rfl⟩ := inLayer.mp head
      exact List.isPrefixOf_iff_prefix.mpr pre
    · exact roots _ tail

/-- Redirection to a given copy retains path order, including below a
cell which was already redirected by the enclosing launch. -/
private theorem original {q : Place} {r : List (CellPlaces × Place)} (ok : Redirects r)
    (hp : p.outsideCopies = true) (hq : q.outsideCopies = true)
    (cover : (p.redirectBy r).covers (q.redirectBy r) = true) : p.covers q = true := by
  unfold Place.redirectBy at cover
  cases a : r.find? (fun (x, _) => x.covers p) with
  | none =>
    rw [a] at cover
    cases d : r.find? (fun (x, _) => x.covers q) with
    | none => rw [d] at cover; exact cover
    | some t =>
      rw [d] at cover
      exact (differentRoots hp (ok.copies t (List.mem_of_find?_eq_some d)).1
        (ov_covers_iff.mp cover).1.symm).elim
  | some x =>
    rw [a] at cover
    have hx := List.mem_of_find?_eq_some a
    cases d : r.find? (fun (x, _) => x.covers q) with
    | none =>
      rw [d] at cover
      exact (differentRoots hq (ok.copies x hx).1 (ov_covers_iff.mp cover).1).elim
    | some t =>
      rw [d] at cover
      have ht := List.mem_of_find?_eq_some d
      obtain ⟨root, sub⟩ := ov_covers_iff.mp cover
      have same := ok.unique t ht x hx root
      have xp := List.find?_some a
      have tq := List.find?_some d
      change x.1.covers p = true at xp
      change t.1.covers q = true at tq
      rw [same] at tq
      simp only [(ok.copies x hx).2, (ok.copies t ht).2, List.nil_append, same] at sub
      obtain ⟨l, atP⟩ := Option.isSome_iff_exists.mp xp
      obtain ⟨l', atQ⟩ := Option.isSome_iff_exists.mp tq
      rw [atP, atQ] at sub
      exact CellPlaces.below_covers atP atQ sub

/-- A place a cell covers has the root of the place the cell names. -/
theorem coveredRoot {d : CellPlaces} {q : Place} (h : d.covers q = true) : q.root = d.root := by
  obtain ⟨p, _, part, cover⟩ := (d.covers_iff q).mp h
  exact (ov_covers_iff.mp cover).1.trans part.root

private theorem awayFromCells {r : List (CellPlaces × Place)} {q : Place} {cl : Cell}
    (ok : Redirects r) (here : ∃ dest, (cl.places, dest) ∈ r)
    (plain : cl.cell.outsideCopies = true) : cl.places.covers (q.redirectBy r) ≠ true := by
  intro cover
  unfold Place.redirectBy at cover
  split at cover
  · rename_i x dest found
    exact differentRoots plain (ok.copies _ (List.mem_of_find?_eq_some found)).1
      (coveredRoot cover).symm
  · rename_i miss
    obtain ⟨dest, mem⟩ := here
    have h := List.find?_eq_none.mp miss (cl.places, dest) mem
    simp [cover] at h

private theorem belowTarget {r front : List (CellPlaces × Place)} {q : Place}
    (ok : Redirects r) (hp : p.outsideCopies = true) (hq : q.outsideCopies = true)
    (here : ∃ (d : CellPlaces) (sub : Path) (dest : Place), d.Part p sub ∧ (d, dest) ∈ front)
    (fresh : ∀ x ∈ front, x.2.root ≠ (p.redirectBy r).root) :
    (p.redirectBy r).covers (q.redirectBy (front ++ r)) ≠ true := by
  intro cover
  unfold Place.redirectBy at cover
  rw [List.find?_append] at cover
  cases d : front.find? (fun (x, _) => x.covers q) with
  | none =>
    rw [d] at cover
    have h := original ok hp hq cover
    obtain ⟨cell, sub, dest, part, mem⟩ := here
    have miss := List.find?_eq_none.mp d (cell, dest) mem
    exact miss ((cell.covers_iff q).mpr ⟨p, sub, part, h⟩)
  | some t =>
    rw [d] at cover
    exact fresh t (List.mem_of_find?_eq_some d) (ov_covers_iff.mp cover).1

private theorem emitMembers (m : Machine P) (s : StrandId) (es : List EvKind) :
    (m.emit s es).members = m.members := by
  unfold Machine.emit
  split <;> rfl

private theorem claimsMembers (as : List Access) (m : Machine P) :
    (m.noteClaims as).members = m.members := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

private theorem setCountsAt (m : Machine P) (o : StrandId) (cs : Counts) :
    (m.setCounts o cs).counts o = cs := by
  simp [Machine.setCounts, Machine.counts]

/-- Allocation is contiguous even for a launch with no new strands.
Each new membership records the offset used to allocate its strand. -/
private structure Installed (before after : Machine P) (o : StrandId)
    (site first size : Nat) (ids : List StrandId) : Prop where
  allocated : ∀ z ∈ ids, ∃ j, j < size ∧ z = o ++ [(before.counts o).started + j]
  keys : ∀ z key, (z, key) ∈ after.members → (z, key) ∉ before.members →
    key.origin = o ∧ key.site = site ∧ key.taken = true ∧
    ∃ j, j < size ∧ key.index = first + j ∧ z = o ++ [(before.counts o).started + j]
  bound : ∀ q : Place, (∀ z ∈ ids, ∀ name, q.root ≠ .binding (z, 0) name) →
    PlaceAgrees after.store before.store q

private theorem prepend {o : StrandId} {site i size : Nat} {u : Machine P}
    (rest : Installed u n o site (i+1) size ids)
    (count : (u.counts o).started = (m.counts o).started + 1)
    (keys : u.members = m.members ++
      [(o ++ [(m.counts o).started], { origin := o, site, index := i, taken := true })])
    (bound : ∀ q : Place, (∀ label, q.root ≠ .binding (o ++ [(m.counts o).started], 0) label) →
      PlaceAgrees u.store m.store q) :
    Installed m n o site i (size + 1) ((o ++ [(m.counts o).started]) :: ids) := by
  constructor
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | mem
    · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
    · obtain ⟨j, hj, hjw⟩ := rest.allocated w mem
      exact ⟨j+1, Nat.succ_lt_succ hj, by rw [hjw, count, Nat.add_right_comm, Nat.add_assoc]⟩
  · intro w k mem fresh
    by_cases added : (w, k) ∈ u.members
    · rw [keys, List.mem_append] at added
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (added.resolve_left fresh))
      exact ⟨rfl, rfl, rfl, 0, Nat.zero_lt_succ _, by simp, by simp⟩
    · obtain ⟨org, loc, taken, j, hj, ix, eq⟩ := rest.keys w k mem added
      refine ⟨org, loc, taken, j+1, Nat.succ_lt_succ hj, by omega, ?_⟩
      rw [eq, count, Nat.add_right_comm, Nat.add_assoc]
  · intro q sep
    exact PlaceFrame.chain (rest.bound q (fun u hu => sep u (List.mem_cons_of_mem _ hu)))
      (bound q (sep _ (List.mem_cons_self ..)))

private theorem installed (m : Machine P) (s o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (i : Nat) (entries : List (P × List (String × Held))) :
    Installed m (startMembers m s o site cells r i entries).1 o site i entries.length
      (startMembers m s o site cells r i entries).2 := by
  induction entries generalizing m i with
  | nil =>
    exact ⟨by simp [startMembers], fun _ _ mem fresh => (fresh mem).elim,
      fun _ _ => PlaceFrame.same _ _⟩
  | cons e es ih =>
    obtain ⟨point, args⟩ := e
    simp only [startMembers, List.length_cons]
    refine prepend (ih _ (i+1)) ?_ ?_ ?_
    · simp [Machine.counts, Machine.emit_origins, Machine.setCounts]
    · rw [emitMembers]
      rfl
    · intro q sep
      rw [Machine.emit_store]
      exact bindApart _ _ sep

private theorem atTarget {r : StrandReach} {cl : CellPart} {a : Access}
    (h : a ∈ cl.reductionAccesses r) : a.place = cl.cell.redirectBy r.redirect := by
  cases family : cl.family <;> simp [CellPart.reductionAccesses, family] at h
  · rcases h with rfl | rfl <;> rfl
  · subst a
    rfl

theorem writeAt (r : StrandReach) (cl : CellPart) :
    ({ kind := .write, place := cl.cell.redirectBy r.redirect } : Access) ∈
      cl.reductionAccesses r := by
  cases family : cl.family <;> simp [CellPart.reductionAccesses, family]

/-- The separating judgment used for this particular pair, in both orders,
with its proof steps in the certified case. -/
private theorem pairAt {o : StrandId} {site count i j : Nat} {a d : FootAccess Q}
    (fits : (V o site).fitsLaunch true count = true) (permitted : (V o site).permits J = true)
    (hi : i < count) (hj : j < count) (ne : i ≠ j)
    (ha : a ∈ ((V o site).member i).accesses) (hd : d ∈ ((V o site).member j).accesses) :
    ∃ sep, (sep = J.separate ∨ ∃ l basis rels, V o site = .certified l ∧
        judgeProofSteps (J.steps l) basis l.steps = .ok rels ∧ sep = J.separateWith rels) ∧
      pairOk sep ((V o site).acc J) a d = true ∧ pairOk sep ((V o site).acc J) d a = true := by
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
    have back := permitted j lj i li
    simp [ne.symm, List.getElem?_eq_getElem li, List.getElem?_eq_getElem lj,
      Judges.pairPermits] at back
    simp [SiteView.member, List.getD, li, lj] at ha hd
    exact ⟨J.separate, .inl rfl, ok.2 a ha d hd, back.2 d hd a ha⟩
  | loop it =>
    rw [view] at permitted ha hd
    simp [SiteView.permits, Judges.loopPermits, Judges.pairPermits] at permitted
    exact ⟨J.separate, .inl rfl, permitted.2 a ha d hd, permitted.2 d hd a ha⟩
  | certified l =>
    rw [view] at permitted ha hd
    simp [SiteView.permits, Judges.certifiedPermits] at permitted
    obtain ⟨basis, rels, steps, pairs⟩ := steps_hold_of_certificate J l permitted.1
    exact ⟨J.separateWith rels, .inr ⟨l, basis, rels, rfl, steps, rfl⟩,
      pairOk_of_firstOverlapping_none _ _ _ pairs a d ha hd,
      pairOk_of_firstOverlapping_none _ _ _ pairs d a hd ha⟩

/-- How a child's write reaches the target: at a root of the child's own,
or from above the target and under no original cell, since a write
under a cell would reach a private copy. -/
private def Hits (b : MemberSite P) (z : StrandId) (a : Access) (p : Place) : Prop :=
  (OwnRoot z a.place.root ∧ a.place.root = p.root) ∨
    (a.place.covers p = true ∧ ∀ cl ∈ b.cells, cl.places.covers a.place ≠ true)

private theorem Hits.root {z : StrandId} {a : Access} (h : Hits b z a p) :
    a.place.root = p.root := by
  rcases h with ⟨_, e⟩ | ⟨cover, _⟩
  · exact e
  · exact (ov_covers_iff.mp cover).1.symm

/-- A change made below a direct child must be visible to the permission
at the common site. -/
private structure Change (V : Views Q) (den : Denotes Q) (m : Machine P)
    (b : MemberSite P) (ids : List StrandId) (p : Place) (origin : StrandId) : Prop where
  witness : ∃ z key a, z ∈ ids ∧ b.Starts z key ∧ z <+: origin ∧
    AccessCovered V den m z key a ∧ a.writes = true ∧ Hits b z a p

/-- Two children of one launch own no root in common. -/
private theorem ownBoth {z w : StrandId} {r : Root} (hz : OwnRoot z r) (hw : OwnRoot w r)
    (len : z.length = w.length) : z = w := by
  cases r with
  | binding a _ | state a | frozen a | word a =>
    rcases a with ⟨x, i⟩
    simp only [OwnRoot, ownRootB, List.isPrefixOf_iff_prefix] at hz hw
    exact Lineage.equal (Lineage.shorter hz hw (Nat.le_of_eq len)) (Nat.le_of_eq len.symm)
  | constant => simp [OwnRoot, ownRootB] at hz

/-- A sibling's access to a root this child owns has no cover. -/
private theorem ownApart {z w : StrandId} {l : MemberKey} {a d : Access}
    (members : ∀ x ∈ b.start.members, x ∈ m.members)
    (xz : b.Starts z k) (xw : b.Starts w l) (different : z ≠ w)
    (own : OwnRoot z a.place.root) (dc : AccessCovered V den m w l d)
    (same : d.place.root = a.place.root) : False := by
  rw [← same] at own
  rcases dc with mine | ⟨apart, _⟩
  · apply different
    apply ownBoth own mine
    rw [xz.2.2.2.2.1, xw.2.2.2.2.1, xz.1, xw.1]
    simp
  · refine apart z k (members _ xz.2.2.2.2.2.2) (xz.1.trans xw.1.symm) ?_ own
    rw [xz.2.1, xw.2.1, xz.1, xw.1]

section
variable [Code C P] {c : C}

private theorem replaced {t : Strand P} (h : (m.setStrand t).strand? t.id = some st) :
    st = t := by
  have found : st ∈ (m.setStrand t).strands := List.mem_of_find?_eq_some h
  have id := strand?_id h
  obtain ⟨x, _, eq⟩ := List.mem_map.mp found
  split at eq
  · exact eq.symm
  · rename_i ne
    subst st
    exact (ne (beq_iff_eq.mpr id)).elim

/-- What the step at a taken launch does to the machine its row leaves:
the origin's next site is counted, the members start, and the starter waits
for them. -/
theorem launchStep (launch : b.Occurs c env m) :
    ∃ base : Machine P, base.store = b.store ∧ base.members = b.before.members ∧
      (base.counts b.frame.origin).started = (b.before.counts b.frame.origin).started ∧
      base.strands = b.before.strands ∧
      (base.counts b.frame.origin).sites = (b.before.counts b.frame.origin).sites + 1 ∧
      let pair := startMembers base b.starter.id b.frame.origin
        (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries
      let waiting := { b.starter with
        steps := b.starter.steps + 1, mode := .joining pair.2 b.cells b.next }
      b.start.store = pair.1.store ∧ b.start.members = pair.1.members ∧
        b.start.strands = (pair.1.setStrand waiting).strands ∧
        b.start.origins = pair.1.origins := by
  obtain ⟨_, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, choice, step, _⟩ := launch
  let o := b.frame.origin
  let cs := b.before.counts o
  let a := b.before.afterRow b.starter.id b.store evs
  let base := a.setCounts o { cs with sites := cs.sites + 1 }
  refine ⟨base, Machine.afterRow_store .., ?_, ?_, ?_, ?_, ?_⟩
  · simp only [base, a, Machine.setCounts, Machine.afterRow, claimsMembers, emitMembers]
  · dsimp only [base, o]
    rw [setCountsAt]
  · exact Machine.afterRow_strands ..
  · dsimp only [base, o]
    rw [setCountsAt]
  · unfold stepBy stepStrand at step
    cases ended : b.before.ended with
    | some _ => simp [ended] at step
    | none =>
      cases done : b.starter.completed <;> cases res : b.before.exhausted env <;>
        simp only [ended, current, done, res, Bool.false_eq_true, ↓reduceIte] at step <;>
        try contradiction
      simp only [pending, run, rowStep, stack] at step
      have ran : execRow ({ b.starter with steps := b.starter.steps + 1 }).reach
          (Code.rowAt c b.frame.point b.frame.act) b.before.store [] =
          .ok b.store evs (.overlap b.entries b.cells b.next) := row
      simp only [Strand.reach] at ran step
      rw [ran] at step
      have same : a.counts o = cs := Machine.afterRow_counts ..
      simp only [applyControl] at step
      change a.counts b.frame.origin = b.before.counts b.frame.origin at same
      unfold a Machine.afterRow at same
      simp only [same, choice, ↓reduceIte] at step
      split at step
      · have eq := Option.some.inj step
        rw [← eq]
        refine ⟨rfl, rfl, ?_, rfl⟩
        simp only [stack, pending, done]
        rfl
      · contradiction

private theorem installedAt (wait : MemberWaiting c env m y k st b ids n) :
    st.id = y ∧ st.frames = b.starter.frames ∧ st.reach = b.starter.reach ∧
    Installed { b.before with store := b.store } b.start b.frame.origin
      (b.before.counts b.frame.origin).sites 0 b.entries.length ids := by
  obtain ⟨base, store, members, count, _, _, data⟩ := launchStep wait.launch
  obtain ⟨_, paused⟩ := wait.paused
  let pair := startMembers base b.starter.id b.frame.origin
    (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries
  let t := { b.starter with steps := b.starter.steps + 1, mode := .joining pair.2 b.cells b.next }
  have updated : (pair.1.setStrand t).strand? t.id = some st := by
    have fromStart : b.start.strand? b.starter.id = some st := paused.id.symm ▸ wait.same
    unfold Machine.strand? at fromStart
    rw [data.2.2.1] at fromStart
    exact fromStart
  have eq := replaced updated
  have mode := wait.waiting
  rw [eq] at mode
  have order : pair.2 = ids := (Mode.joining.inj mode).1
  refine ⟨strand?_id wait.current, by rw [eq], by rw [eq] <;> rfl, ?_⟩
  have born : Installed base pair.1 b.frame.origin (b.before.counts b.frame.origin).sites 0
      b.entries.length pair.2 := installed _ _ _ _ _ _ _ _
  rw [order] at born
  constructor
  · intro z hz
    obtain ⟨j, hj, eq⟩ := born.allocated z hz
    exact ⟨j, hj, by rw [eq, count]; rfl⟩
  · intro z key mem fresh
    rw [data.2.1] at mem
    obtain ⟨x, y, t, j, hj, idx, eq⟩ :=
      born.keys z key mem (by rw [members]; exact fresh)
    exact ⟨x, y, t, j, hj, idx, by rw [eq, count]; rfl⟩
  · intro q sep
    rw [data.1]
    have kept := born.bound q sep
    rw [store] at kept
    exact kept

/-- The waiting starter is the launching record in another mode: it keeps
whether it is a member and where its result goes. -/
theorem waitingRecord (wait : MemberWaiting c env m y k st b ids n) :
    st.member = b.starter.member ∧ st.resultTo = b.starter.resultTo := by
  obtain ⟨base, _, _, _, _, _, data⟩ := launchStep wait.launch
  obtain ⟨_, paused⟩ := wait.paused
  let pair := startMembers base b.starter.id b.frame.origin
    (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries
  let t := { b.starter with steps := b.starter.steps + 1, mode := .joining pair.2 b.cells b.next }
  have updated : (pair.1.setStrand t).strand? t.id = some st := by
    have fromStart : b.start.strand? b.starter.id = some st := paused.id.symm ▸ wait.same
    unfold Machine.strand? at fromStart
    rw [data.2.2.1] at fromStart
    exact fromStart
  have eq := replaced updated
  rw [eq]
  exact ⟨rfl, rfl⟩

/-- A key new at a launch is that of a direct child of the launch. -/
theorem startsOf (launch : b.Occurs c env m) {z : StrandId} {l : MemberKey}
    (born : (z, l) ∈ b.start.members) (fresh : (z, l) ∉ b.before.members) : b.Starts z l := by
  obtain ⟨base, _, members, count, _, _, data⟩ := launchStep launch
  have batch : Installed base _ b.frame.origin (b.before.counts b.frame.origin).sites 0
      b.entries.length _ := installed base b.starter.id b.frame.origin
    (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries
  have added := born
  rw [data.2.1] at added
  obtain ⟨org, site, taken, j, hj, index, child⟩ := batch.keys z l added (by rw [members]; exact fresh)
  refine ⟨org, ?_, taken, ?_, ?_, fresh, born⟩
  · rw [org, site]
  · omega
  · rw [org, index, Nat.zero_add, ← count]
    exact child

/-- A key new at the launch of the site a waiting starter waits at is a
direct child of that launch. -/
theorem startsAt (wait : MemberWaiting c env m y k st b ids n)
    {z : StrandId} {l : MemberKey} (born : (z, l) ∈ b.start.members)
    (fresh : (z, l) ∉ b.before.members) : b.Starts z l :=
  startsOf wait.launch born fresh

/-- A step of this child which changes a pre-existing target must
have written above it. Its trace entry supplies a permission cover. -/
private theorem changeOfAccess (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y k st b ids n)
    {cl : CellPart} (hc : cl.In b.cells) {z origin : StrandId} (hz : z ∈ ids) (under : z <+: origin)
    (members : ∀ x ∈ b.start.members, x ∈ m.members)
    {a : Access} {e : Event} {i : Nat} (seen : m.trace[i]? = some e)
    (access : e.kind = .access a) (atOrigin : e.origin = origin)
    (program : m.objectReleaseAt i = false) (write : a.writes = true)
    (overlap : a.place.overlaps (b.starter.reached cl.cell) = true)
    {q : Place} {front : List (CellPlaces × Place)} (name : q.outsideCopies = true)
    (hit : a.place = q.redirectBy (front ++ b.starter.reach.redirect))
    (inner : Redirects (front ++ b.starter.reach.redirect))
    (outer : Redirects b.starter.reach.redirect)
    (maps : ∀ d ∈ b.cells, ∃ dest, (d.places, dest) ∈ front)
    (fresh : ∀ x ∈ front, x.2.root ≠ (b.starter.reached cl.cell).root) :
    Change V den m b ids (b.starter.reached cl.cell) origin := by
  obtain ⟨child, key, _, born, newKey, _⟩ := wait.children z hz
  have cov := facts.faithful.covered i e a z key seen access program (members _ born)
    (startsAt wait born newKey).2.2.1 (atOrigin.symm ▸ under)
  have names := Ordinary.originalCell facts.faithful.names wait.launch
  have no : (b.starter.reached cl.cell).covers a.place ≠ true := by
    rw [hit]
    obtain ⟨cell, mem, _, part⟩ := hc.mem
    obtain ⟨dest, listed⟩ := maps cell mem
    have plain : cl.cell.outsideCopies = true := part.outside.trans (names cell mem)
    exact belowTarget outer plain name ⟨_, _, dest, part, listed⟩ fresh
  have above := (Bool.or_eq_true_iff.mp overlap).resolve_right no
  refine ⟨z, key, a, hz, startsAt wait born newKey, under, cov, write, .inr ⟨above, ?_⟩⟩
  intro d hd
  rw [hit]
  obtain ⟨dest, mem⟩ := maps d hd
  exact awayFromCells inner ⟨dest, List.mem_append.mpr (.inl mem)⟩ (names d hd)

private theorem incompatible (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (members : ∀ x ∈ b.start.members, x ∈ m.members)
    {z w : StrandId} {l : MemberKey} {a d : Access}
    (xz : b.Starts z k) (xw : b.Starts w l) (different : z ≠ w)
    (ac : AccessCovered V den m z k a) (dc : AccessCovered V den m w l d)
    (aw : a.writes = true) (dw : d.writes = true)
    (ha : Hits b z a p) (hd : Hits b w d p) (plain : p.root.isFrozen = false) : False := by
  have same : d.place.root = a.place.root := hd.root.trans ha.root.symm
  have oldA : ¬ OwnRoot z a.place.root := fun own => ownApart members xz xw different own dc same
  have oldD : ¬ OwnRoot w d.place.root :=
    fun own => ownApart members xw xz (Ne.symm different) own ac same.symm
  obtain ⟨ap, away⟩ : a.place.covers p = true ∧ ∀ cl ∈ b.cells, cl.places.covers a.place ≠ true := by
    rcases ha with ⟨own, _⟩ | h
    · exact (oldA own).elim
    · exact h
  have dp : d.place.covers p = true := by
    rcases hd with ⟨own, _⟩ | h
    · exact (oldD own).elim
    · exact h.1
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, choice, step, rest⟩ := launch
  have through : PassesThrough c env m b.before := ⟨pre, .step _ _ _ (.strand b.starter.id) step rest⟩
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
  obtain ⟨_, u, hu, ownU, wu, locU⟩ := (ac.ofWrite aw).resolve_left oldA
  obtain ⟨_, v, hv, ownV, wv, locV⟩ := (dc.ofWrite dw).resolve_left oldD
  rw [ko, ks] at hu locU
  rw [lo, ls] at hv locV
  obtain ⟨sep, valid, ok, back⟩ := pairAt fits (facts.permitted _ _ choice) ki li ne hu hv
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
            obtain ⟨sub, part⟩ := cell.parts x dx
            exact (away _ (List.getElem_mem h) ((CellPlaces.covers_iff _ _).mpr ⟨x, sub, part, covers⟩)).elim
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
  have disjoint := apart_of_proved facts.separation valid ne dx dt proof
    (proved_of_pairOk ownU ownV (by rw [left, Bool.true_or]) noAcc hq hr back)
  have bad := ov_unfrozen plain (ov_clear_covers disjoint (ov_covers_trans xa ap) (ov_covers_trans td dp))
  simp [Place.overlaps, ov_covers_refl] at bad

/-- Two places that cover a common place overlap. -/
theorem overlapsOfCommon {p q x : Place} (hp : p.covers x = true) (hq : q.covers x = true) :
    p.overlaps q = true := by
  obtain ⟨rp, pp⟩ := ov_covers_iff.mp hp
  obtain ⟨rq, pq⟩ := ov_covers_iff.mp hq
  rcases ov_prefix_total p.path q.path x.path pp pq with h | h
  · exact Bool.or_eq_true_iff.mpr (.inl (ov_covers_iff.mpr ⟨rq.symm.trans rp, h⟩))
  · exact Bool.or_eq_true_iff.mpr (.inr (ov_covers_iff.mpr ⟨rp.symm.trans rq, h⟩))

/-- Two writes of different children of the launch, each covered by its
member's view, do not overlap when the second is at a root its child owns or
away from every cell. Each cover may be judged at its own machine, the
actual one or an isolated one, as long as it lists the launch's members. -/
theorem writesApart (facts : MemberFacts c env J V den T m) (launch : b.Occurs c env m)
    {n₁ n₂ : Machine P} (atOne : ∀ x ∈ b.start.members, x ∈ n₁.members)
    (atTwo : ∀ x ∈ b.start.members, x ∈ n₂.members)
    {z z' : StrandId} {k l : MemberKey} {a d : Access}
    (xz : b.Starts z k) (xw : b.Starts z' l) (different : z ≠ z')
    (ac : AccessCovered V den n₁ z k a) (dc : AccessCovered V den n₂ z' l d)
    (aw : a.writes = true) (dw : d.writes = true)
    (reach : OwnRoot z' d.place.root ∨ ∀ cl ∈ b.cells, cl.places.covers d.place ≠ true)
    (plain : d.place.root.isFrozen = false) : a.place.overlaps d.place = false := by
  cases over : a.place.overlaps d.place with
  | false => rfl
  | true =>
  exfalso
  have same : d.place.root = a.place.root := by
    apply Classical.byContradiction
    intro ne
    rw [ov_overlaps_of_root (fun e => ne e.symm)] at over
    cases over
  have oldA : ¬ OwnRoot z a.place.root :=
    fun own => ownApart (m := n₂) atTwo xz xw different own dc same
  have oldD : ¬ OwnRoot z' d.place.root :=
    fun own => ownApart (m := n₁) atOne xw xz (Ne.symm different) own ac same.symm
  have away := reach.resolve_left oldD
  obtain ⟨x, ap, dp⟩ : ∃ x : Place, a.place.covers x = true ∧ d.place.covers x = true := by
    rcases Bool.or_eq_true_iff.mp over with h | h
    · exact ⟨d.place, h, ov_covers_refl _⟩
    · exact ⟨a.place, ov_covers_refl _, h⟩
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, choice, step, rest⟩ := launch
  have through : PassesThrough c env m b.before :=
    ⟨pre, .step _ _ _ (.strand b.starter.id) step rest⟩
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
  obtain ⟨_, fa, hu, ownU, wu, locU⟩ := (ac.ofWrite aw).resolve_left oldA
  obtain ⟨_, fb, hv, ownV, wv, locV⟩ := (dc.ofWrite dw).resolve_left oldD
  rw [ko, ks] at hu locU
  rw [lo, ls] at hv locV
  obtain ⟨sep, valid, ok, back⟩ := pairAt fits (facts.permitted _ _ choice) ki li ne hu hv
  have noAcc : accumulatingPair ((V b.frame.origin
      (b.before.counts b.frame.origin).sites).acc J) fa.use fb.use = false := by
    cases useV : fb.use.cell? with
    | none => cases useU : fa.use.cell? <;> simp [accumulatingPair, useU, useV]
    | some j =>
      by_cases h : j < b.cells.length
      · have entry := List.getElem?_eq_getElem h
        obtain ⟨q, eq, cell⟩ := (cells j _ entry).2 l.index fb hv useV
        rcases locV with absent | ⟨q', t, someQ, dt, covers⟩
        · simp [eq] at absent
        · have same := Option.some.inj (someQ.symm.trans eq)
          subst q'
          obtain ⟨sub, part⟩ := cell.parts t dt
          exact (away _ (List.getElem_mem h) ((CellPlaces.covers_iff _ _).mpr ⟨t, sub, part, covers⟩)).elim
      · have miss := numbers j
        simp [h] at miss
        cases useU : fa.use.cell? with
        | none => simp [accumulatingPair, useU, useV]
        | some i =>
          by_cases hij : i = j
          · subst hij
            simp [accumulatingPair, useU, useV, miss]
          · simp [accumulatingPair, useU, useV, hij]
  have left := wu aw
  have right := wv dw
  simp only [pairOk, ownU, ownV, left, right, noAcc, Bool.false_or, Bool.true_or,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  rcases locU with absent | ⟨q, x', hq, dx, xa⟩
  · simp [absent] at ok
  rcases locV with absent | ⟨r, t, hr, dt, td⟩
  · simp [absent] at ok
  have proof : sep q r = .proved := by simpa [hq, hr] using ok
  have disjoint := apart_of_proved facts.separation valid ne dx dt proof
    (proved_of_pairOk ownU ownV (by rw [left, Bool.true_or]) noAcc hq hr back)
  have bad := ov_unfrozen (by rw [ov_frozen_covers dp]; exact plain)
    (ov_clear_covers disjoint (ov_covers_trans xa ap) (ov_covers_trans td dp))
  simp [Place.overlaps, ov_covers_refl] at bad

/-- A path on which the endpoints disagree has a step that fails to
preserve the place. -/
private theorem changed {start : Machine P} (path : Reaches c env start m)
    (bad : ¬ PlaceAgrees start.store m.store p) :
    ∃ (u v : Machine P) (s : StepSource), Reaches c env start u ∧ stepAt c env u s = some v ∧ Reaches c env v m ∧
      ¬ PlaceAgrees u.store v.store p := by
  induction path with
  | refl => exact (bad (PlaceFrame.same _ _)).elim
  | step a b d s step rest ih =>
    by_cases h : PlaceAgrees a.store b.store p
    · obtain ⟨u, v, r, first, next, last, diff⟩ := ih (fun eq => bad (PlaceFrame.chain h eq))
      exact ⟨u, v, r, .step _ _ _ _ step first, next, last, diff⟩
    · exact ⟨a, b, s, .refl _, step, rest, h⟩

/-- The two steps need not lie on one chosen path. Each is judged at
the same launch with the covers of the common endpoint. -/
private theorem protectedTarget (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (members : ∀ x ∈ b.start.members, x ∈ m.members)
    (outside : OutsidePreserves c env b.start m y p)
    (internal : ∀ u v (s : StepSource), Reaches c env b.start u → stepAt c env u s = some v →
      Reaches c env v m → y <+: u.originOf s.concerns → ¬ PlaceAgrees u.store v.store p →
      Change V den m b ids p (u.originOf s.concerns))
    (plain : p.root.isFrozen = false)
    (alone : ∀ z ∈ ids, OutsidePreserves c env b.start m z p →
      PlaceAgrees m.store b.start.store p) : PlaceAgrees m.store b.start.store p := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u, v, s, pre, step, post, diff⟩ :=
    changed launch.2.2.2.2.2.2.2.2 (fun h => bad (reverse h))
  have inside : y <+: u.originOf s.concerns := by
    apply Classical.byContradiction
    intro h
    exact diff (outside u v s pre step post h)
  obtain ⟨z, key, a, hz, xz, _, ac, aw, ha⟩ :=
    (internal u v s pre step post inside diff).witness
  apply bad
  apply alone z hz
  intro u' v' s' pre' step' post' other
  apply Classical.byContradiction
  intro diff'
  have inside' : y <+: u'.originOf s'.concerns := by
    apply Classical.byContradiction
    intro h
    exact diff' (outside u' v' s' pre' step' post' h)
  obtain ⟨w, l, d, _, xw, under, dc, dw, hd⟩ :=
    (internal u' v' s' pre' step' post' inside' diff').witness
  exact incompatible facts launch members xz xw (fun e => other (e ▸ under)) ac dc aw dw ha hd plain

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
    ∀ cl : CellPart, cl.In b.cells → a.place.overlaps (b.starter.reached cl.cell) = false
  leaves : ∀ cl : CellPart, cl.In b.cells →
    let p := cl.copy (z, 0)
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
    have ok := (clean e he a ha).1 cl hc
    simp only [CellPart.copyAccess, Bool.and_eq_true_iff] at ok
    simpa [Strand.reached] using ok.1
  · intro cl hi
    have h := last t seen (ended.symm.trans done) cl hi
    dsimp only at h ⊢
    rw [initial cl hi] at h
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

/-- Each child of a ready join has returned in its run alone from the launch. -/
theorem returns (facts : MemberFacts c env J V den T m) (ready : JoinReady c env m y k st b ids n)
    (z : StrandId) (hz : z ∈ ids) : ∃ (u : Machine P) (t : Strand P),
      StepsAlone c env.solo z (fun _ => True) b.start u ∧ u.strand? z = some t ∧ t.completed = true := by
  obtain ⟨_, child, u, h⟩ := returned facts ready z hz
  obtain ⟨t, seen, control, _⟩ := h.position.control
  exact ⟨u, t, h.position.alone, seen, control.2.1.symm.trans h.done⟩

private theorem typedCopy {f : Family} {U : Owned → Prop} {value : Option Held}
    (law : f.Lawful U) (mark : ∀ v, f = .mark v → value ≠ none → U v)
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
    · exact .inr ⟨_, eq, mark v rfl (by rw [eq]; simp)⟩
    · exact .inl eq

/-- What `CellsLawfulIn` gives of each part of a launched site's cells. -/
theorem partLawful (facts : MemberFacts c env J V den T m)
    (launch : b.Occurs c env m) (cl : CellPart) (hc : cl.In b.cells) :
    cl.family.Lawful (T cl.cell) ∧
    (cl.family.Holds (T cl.cell) (b.store.get? (b.starter.reached cl.cell)) ∨
      cl.sub ≠ [] ∧ b.store.get? (b.starter.reached cl.cell) = none) ∧
    cl.EntryTypeAtJoin c env m b.starter b.cells b.next (T cl.cell) := by
  obtain ⟨pre, current, run, pending, ⟨fs, stack⟩, ⟨evs, row⟩, _, step, rest⟩ := launch
  exact facts.lawful _ _ _ _ _ _ _ _ _ _ ⟨pre, .step _ _ _ (.strand b.starter.id) step rest⟩
    (List.mem_of_find?_eq_some current) run pending stack row hc

/-- What a part a join may combine holds at the launch: the join reads an
operation's, so it holds a value. -/
theorem targetHolds (facts : MemberFacts c env J V den T m) (launch : b.Occurs c env m)
    {cl : CellPart} (hc : b.Uses c env cl) :
    cl.family.Holds (T cl.cell) (b.store.get? (b.starter.reached cl.cell)) := by
  rcases (partLawful facts launch cl hc.1).2.1 with holds | ⟨_, empty⟩
  · exact holds
  · cases family : cl.family with
    | mark v => exact trivial
    | op identity combine =>
      exfalso
      let a : Access := { kind := .read, place := b.starter.reached cl.cell }
      have mem : a ∈ cl.reductionAccesses b.starter.reach := by
        simp only [CellPart.reductionAccesses, family]
        exact List.mem_cons_self
      have ok := (((facts.sites b launch).1.2 cl hc).2 a mem).2.1
      have read := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
      have value : b.store.holds (b.starter.reached cl.cell) = true := by simpa [a] using read
      rw [Store.holds, empty] at value
      cases value

private theorem targetKind (targets : b.Targets c env V den T) {cl : CellPart} (hc : b.Uses c env cl) :
    OrdinaryRoot (b.starter.reached cl.cell).root ∧
    ∀ o, (b.starter.reached cl.cell).root = .state o → o ∈ b.starter.reach.holding := by
  let a : Access := { kind := .write, place := b.starter.reached cl.cell }
  have admit : a.admitted b.starter.writes = true :=
    (Bool.and_eq_true_iff.mp ((targets.2 cl hc).2 a (writeAt _ _)).2.1).2
  change OrdinaryRoot a.place.root ∧ ∀ o, a.place.root = .state o → o ∈ b.starter.reach.holding
  constructor
  · cases root : a.place.root <;> simp [OrdinaryRoot] <;>
      simp [Access.admitted, root, show a.kind = .write from rfl, show a.claim = false from rfl] at admit
  · intro o root
    simp [Access.admitted, root, Strand.writes, StrandReach.writeHolding] at admit
    exact List.mem_of_mem_take admit.2

theorem targetStorage {w u : Machine P} {t : Strand P} {cl : CellPart}
    (targets : b.Targets c env V den T) (hc : b.Uses c env cl)
    (holds : t.reach.holding = b.starter.reach.holding) :
    MemberRetained w u t (b.starter.reached cl.cell) := by
  obtain ⟨ord, held⟩ := targetKind targets hc
  unfold MemberRetained MemberStorage
  cases root : (b.starter.reached cl.cell).root with
  | binding | constant => exact trivial
  | state o =>
    show o ∈ t.reach.holding
    rw [holds]
    exact held o root
  | frozen | word => rw [root] at ord; cases ord

/-! ## The starter and its subtree between the launch and the join -/

private theorem fromStart (launch : b.Occurs c env m) :
    Reaches c env (Machine.start c) b.start :=
  Lineage.append launch.1 (.step _ _ _ (.strand b.starter.id) launch.2.2.2.2.2.2.2.1 (.refl _))

private theorem stepsAlong {u w : Machine P} {x : StrandId} {count : Nat}
    (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u w)
    (get : ∃ t : Strand P, u.strand? x = some t ∧ count ≤ t.steps) :
    ∃ t : Strand P, w.strand? x = some t ∧ count ≤ t.steps := by
  induction path with
  | refl => exact get
  | step a d e src hstep tail ih =>
    obtain ⟨t, ht, le⟩ := get
    obtain ⟨t₁, h₁, le₁⟩ := StrandSteps.stepCount reach hstep ht
    exact ih (Lineage.append reach (.step _ _ _ src hstep (.refl _))) ⟨t₁, h₁, Nat.le_trans le le₁⟩

/-- A step from the starter's record at the join would raise its count of
steps, which no later step lowers again. -/
private theorem stillStep (ready : JoinReady c env m y k st b ids n) {u v : Machine P}
    {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (rest : Reaches c env v m)
    (get : u.strand? y = some st) : v.strand? y = some st := by
  cases src with
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    have unended := Lineage.openOfReaches rest ready.live
    rw [ended] at unended
    cases unended
  | strand s =>
    by_cases same : y = s
    · subst same
      have kept := (OwnStep.keptWalk c env y).step
        ⟨FrameStep.Rel.refl (FrameStep.inv_reaches reach (FrameStep.inv_start c)),
          strandIds_nodup reach, fun w hw => ⟨w, hw, .inl rfl⟩⟩ (show stepBy c env u y = some v from step)
      obtain ⟨t', found, grows⟩ := kept.own st get
      rcases grows with rfl | adv
      · exact found
      · obtain ⟨t'', last, le⟩ := stepsAlong (Lineage.append reach (.step _ _ _ _ step (.refl _))) rest
          ⟨t', found, Nat.le_refl _⟩
        rw [ready.wait.current] at last
        cases last
        rw [adv.1] at le
        omega
    · exact StrandSteps.otherKeeps reach step get same
  | host s =>
    by_cases same : y = s
    · subst same
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold produceStep at step
      rw [get] at step
      simp [ready.wait.waiting] at step
    · exact StrandSteps.otherKeeps reach step get same

private theorem starterStill (ready : JoinReady c env m y k st b ids n) {u w : Machine P}
    (reach : Reaches c env (Machine.start c) u) (path : Reaches c env u w)
    (rest : Reaches c env w m) (get : u.strand? y = some st) : w.strand? y = some st := by
  induction path with
  | refl => exact get
  | step a d e src hstep tail ih =>
    exact ih (Lineage.append reach (.step _ _ _ src hstep (.refl _))) rest
      (stillStep ready reach hstep (Lineage.append tail rest) get)

/-- The starter's record is the same at every machine between the launch
and the join. -/
private theorem starterAt (ready : JoinReady c env m y k st b ids n) {u : Machine P}
    (path : Reaches c env b.start u) (rest : Reaches c env u m) : u.strand? y = some st :=
  starterStill ready (fromStart ready.wait.launch) path rest ready.wait.same

/-- The starter takes no step there: its join gives it a record that runs rows. -/
private theorem joinMoves {u w : Machine P} {t : Strand P} {e : List Effect} {js : List StrandId}
    {cells : List Cell} {pt : P} (hend : u.ended = none) (hs : u.strand? y = some t)
    (hc : t.completed = false) (hx : u.exhausted env = false) (hp : t.pending = [])
    (hm : t.mode = .joining js cells pt) (h : stepStrand c env u y = .next w e) :
    ∃ t' : Strand P, w.strands = Strands.setL u.strands t' ∧ t'.id = t.id ∧ t'.mode = .run := by
  simp only [stepStrand, hend, hs, hc, hx, hp, hm, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · rename_i m₃ h₃
    split at h
    · rename_i m₄ h₄
      cases h
      exact Strands.pick (by simp only [Machine.dropActivations, Machine.emit_strands,
        Strands.joinResults_strands _ _ _ h₄, Strands.reduceCells_strands _ _ _ _ h₃])
        (by unfold Strand.goto; split <;> exact ⟨rfl, rfl⟩)
    · cases h
  · cases h

private theorem notStarter (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P}
    {src : StepSource} (path : Reaches c env b.start u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) : src ≠ .strand y := by
  rintro rfl
  have get := starterAt ready path (Lineage.append (.step _ _ _ _ step (.refl _)) rest)
  have after := starterAt ready (Lineage.append path (.step _ _ _ _ step (.refl _))) rest
  have hend := Lineage.openOfReaches (Lineage.append (.step _ _ _ _ step (.refl _)) rest) ready.live
  have hx : u.exhausted env = false := by
    simp [Machine.exhausted]
    exact fun x _ _ => facts.inexhaustible x.id x.steps
  change stepBy c env u y = some v at step
  unfold stepBy at step
  split at step
  · rename_i w e raw
    split at step
    · obtain ⟨t', strands, id, mode⟩ := joinMoves hend get ready.running hx ready.wait.pending
        ready.wait.waiting raw
      cases step
      have found : (commit w e).strand? y = some t' := by
        change w.strands.find? (·.id == y) = some t'
        rw [strands]
        exact Strands.strandAt_setL_self get id.symm
      have same := Option.some.inj (found.symm.trans after)
      rw [same, ready.wait.waiting] at mode
      cases mode
    · contradiction
  · contradiction

/-- The machine invariants of part #1119 along every prefix of the run. -/
private theorem preserves (facts : MemberFacts c env J V den T m) (openEnd : m.ended = none) :
    Lineage.Preserves c env m := by
  apply Lineage.preservesOfRows facts.faithful.stayLocal openEnd
  intro u v t turn mode pending run
  exact turn.row facts.faithful.stayLocal facts.faithful.sites facts.permitted
    (Lineage.controls c env openEnd) mode pending run

/-- Every redirect list of an unfinished strand consists of the copy layers
its launches added, outermost last. -/
private theorem shaped (state : Lineage.State c env m n) {t : Strand P}
    (get : n.strand? t.id = some t) (live : t.completed = false) :
    Redirects t.reach.redirect ∧ CopyRoots t.id t.reach.redirect := by
  refine state.climb (fun v => Redirects v.reach.redirect ∧ CopyRoots v.id v.reach.redirect)
    ?_ ?_ t get live
  · intro v hv _ ctx
    rw [Lineage.reachRedirect v, ((state.get hv).within ctx).2]
    exact ⟨⟨by simp, by simp⟩, by simp [CopyRoots]⟩
  · intro v _ _ _ site parent js _ _ wait ih
    have ok := state.get wait.lookup
    obtain ⟨below, longer⟩ := wait.above ok
    rw [Lineage.reachRedirect v, wait.exact]
    exact extendCopies ih.1 ih.2 below
      (fun pre => by have := Lineage.lengthLe pre; omega) site.cells

/-- An unfinished strand strictly below the waiting starter is a member
below one of its children, and its redirects begin with that child's
copies of every cell of the launch. -/
private theorem under (state : Lineage.State c env m n) (ystill : n.strand? y = some st)
    (wait : st.mode = .joining ids b.cells b.next) (yreach : st.reach = b.starter.reach)
    (ymember : st.member = true) {t : Strand P} (get : n.strand? t.id = some t)
    (live : t.completed = false) :
    y <+: t.id → t.id ≠ y → ∃ z ∈ ids, z <+: t.id ∧ t.member = true ∧
      Inherits z b.cells b.starter.reach.redirect t.reach.redirect := by
  refine state.climb (fun v => y <+: v.id → v.id ≠ y → ∃ z ∈ ids, z <+: v.id ∧ v.member = true ∧
      Inherits z b.cells b.starter.reach.redirect v.reach.redirect) ?_ ?_ t get live
  · intro v hv _ ctx pre _
    obtain ⟨w, hw, nonmember⟩ := state.contexts v hv ctx y ⟨st, ystill⟩ pre
    have e := Option.some.inj (ystill.symm.trans hw)
    rw [← e, ymember] at nonmember
    cases nonmember
  · intro v _ _ vmember site parent js _ _ wait' ih pre ne
    have ok := state.get wait'.lookup
    rcases (wait'.edge ok).parent ok.owner ⟨st, ystill⟩ pre with above | eq
    · by_cases py : parent.id = y
      · have e : st = parent := by
          have h := wait'.atParent
          rw [py, ystill] at h
          exact Option.some.inj h
        subst e
        have same := Mode.joining.inj (wait'.mode.symm.trans wait)
        refine ⟨v.id, ?_, Lineage.self _, vmember, ?_⟩
        · rw [← same.1]
          exact wait'.listed
        · rw [Lineage.reachRedirect v, wait'.exact, same.2.1, yreach]
          exact Inherits.first _ _ _
      · obtain ⟨z, hz, zpre, _, inh⟩ := ih above py
        have zv := Lineage.chain zpre (wait'.above ok).1
        refine ⟨z, hz, zv, vmember, ?_⟩
        rw [Lineage.reachRedirect v, wait'.exact]
        exact inh.extend zv site.cells
    · exact (ne eq.symm).elim

/-- A target predates the launch, so it lies in no activation of a child. -/
private theorem older (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y k st b ids n) {cl : CellPart} (hc : b.Uses c env cl) :
    ∀ z ∈ ids, ∀ act name, (b.starter.reached cl.cell).root = .binding act name → ¬ z <+: act.1 := by
  intro z hz act name eq below
  have write := (((facts.sites b wait.launch).1.2 cl hc).2 _ (writeAt _ _)).2.1
  have place : b.store.placeExists (b.starter.reached cl.cell) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp write).1).1
  have existsRoot := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp place).1).1
  obtain ⟨_, row⟩ := wait.launch.2.2.2.2.2.1
  simp only [eq, Store.rootExists, (PlaceFrame.rowFrame row).1] at existsRoot
  have used := ((FrameStep.inv_reaches wait.launch.1 (FrameStep.inv_start c)).acts _
    (List.contains_iff_mem.mp existsRoot)).2
  obtain ⟨j, _, hzj⟩ := (installedAt wait).2.2.2.allocated z hz
  change z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] at hzj
  rw [hzj] at below
  have lt := used _ _ below
  omega

private theorem childFree (facts : MemberFacts c env J V den T m)
    (wait : MemberWaiting c env m y k st b ids n) {cl : CellPart} (hc : b.Uses c env cl) :
    ∀ z ∈ ids, ∀ name, (b.starter.reached cl.cell).root ≠ .binding (z, 0) name :=
  fun z hz name eq => older facts wait hc z hz (z, 0) name eq (Lineage.self _)

/-- No step removes a membership. -/
private theorem membersKept {u w : Machine P} (reach : Reaches c env (Machine.start c) u)
    (path : Reaches c env u w) : ∀ x ∈ u.members, x ∈ w.members := by
  induction path with
  | refl => exact fun _ h => h
  | step a d e src hstep tail ih =>
    have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) hstep
    exact fun x hx => ih (Lineage.append reach (.step _ _ _ src hstep (.refl _))) x (rel.members x hx)

/-- No step between the launch and the join concerns the starter. -/
private theorem notStarterSource (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P} {src : StepSource}
    (path : Reaches c env b.start u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) : src.concerns ≠ y := by
  intro eq
  cases src with
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    have unended := Lineage.openOfReaches rest ready.live
    rw [ended] at unended
    cases unended
  | strand s =>
    change s = y at eq
    subst eq
    exact notStarter facts ready path step rest rfl
  | host s =>
    change s = y at eq
    subst eq
    have get := starterAt ready path (Lineage.append (.step _ _ _ _ step (.refl _)) rest)
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    rw [get] at step
    simp [ready.wait.waiting] at step

/-- Only the starter runs a frame at the launch's origin. -/
private theorem launchOrigin {u : Machine P} (state : Lineage.State c env m u)
    (ystill : u.strand? y = some st) (yframes : st.frames = b.starter.frames)
    (launch : b.Occurs c env m) {s : StrandId} {t : Strand P} (get : u.strand? s = some t)
    (origin : u.originOf s = b.frame.origin) : s = y := by
  obtain ⟨fs, frames⟩ := launch.2.2.2.2.1
  have ownerY := (state.get ystill).owner
  have ownerS := (state.get get).owner
  have oy : st.origin = b.frame.origin := by
    simp only [Strand.origin, yframes, frames]
  have os : t.origin = b.frame.origin := by
    unfold Machine.originOf at origin
    rw [get] at origin
    exact origin
  rw [oy] at ownerY
  rw [os] at ownerS
  have same := Lineage.Owner.unique ownerS ownerY ⟨_, Lineage.lookupSelf get⟩
    ⟨_, Lineage.lookupSelf ystill⟩
  rw [← Lineage.foundId get, ← Lineage.foundId ystill]
  exact same

/-- A place of an activation of child `z`'s subtree changes only by steps
of the child's branch. A join of the child would be the starter's step. -/
theorem subtreeKept (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) (z : StrandId) (hz : z ∈ ids)
    (p : Place) (act : ActId) (name : String) (root : p.root = .binding act name)
    (below : z <+: act.1) : OutsidePreserves c env b.start m z p := by
  intro u v src path step rest outside
  have launch := ready.wait.launch
  have steps := preserves facts ready.live
  have reach := Lineage.append (fromStart launch) path
  have tail := Lineage.append (.step _ _ _ _ step (.refl _)) rest
  have state := steps.state ⟨reach, tail⟩
  have adv := steps u v src reach step rest state
  obtain ⟨ids', trace, changes, children, _⟩ := adv.locality
  have ystill := starterAt ready path tail
  obtain ⟨_, yframes, _, installed⟩ := installedAt ready.wait
  obtain ⟨j, _, hzj⟩ := installed.allocated z hz
  have notJoined : z ∉ ids' := by
    intro mem
    obtain ⟨_, x, hx⟩ := children z mem
    rw [hzj] at hx
    have origin := (Lineage.sameEdge hx).1
    obtain ⟨t, get, _, _⟩ := adv.stepping
    exact notStarterSource facts ready path step rest
      (launchOrigin state ystill yframes launch get origin.symm)
  have used : Lineage.Reserved u z := by
    obtain ⟨_, key, _, born, _, _⟩ := ready.wait.children z hz
    exact state.records z key (membersKept (fromStart launch) path _ born)
  have away : ∀ x ∈ ids', ¬ z <+: x := by
    intro x hx pre
    obtain ⟨_, j', rfl⟩ := children x hx
    rcases Lineage.lastChild pre with sub | eq
    · exact outside sub
    · exact notJoined (by rw [eq]; exact hx)
  apply memberPlaceFrame _ _ c env u v src _ reach step
  rintro (⟨e, he, a, kind, _, over⟩ | ⟨act', name', root', change⟩)
  · have ok := trace.kind he (by simp [kind])
    rw [kind] at ok
    change Lineage.Allowed _ ids' a.place at ok
    have diff : a.place.root ≠ p.root := by
      rw [root]
      intro eq
      rcases ok with here | ⟨x, hx, there⟩
      · exact outside (Lineage.chain below (here act name eq))
      · exact away x hx (Lineage.chain below (there act name eq))
    have apart : a.place.overlaps p = false := by
      simp [Place.overlaps, Place.covers, diff, Ne.symm diff]
    rw [apart] at over
    cases over
  · rw [root, Root.binding.injEq] at root'
    rw [← root'.1] at change
    rcases changes act with same | eq | joined | ⟨len, fresh⟩
    · exact change same
    · exact outside (by rw [← eq]; exact below)
    · exact away _ joined below
    · obtain ⟨i, eq⟩ := fresh.child
      rw [eq] at below
      rcases Lineage.lastChild below with sub | e
      · exact outside sub
      · exact used.excludes fresh (by rw [eq, ← e]; exact Lineage.self _)

/-- The children's copies change only by steps of their own branch. -/
private theorem copiesKept (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) (z : StrandId) (hz : z ∈ ids) (i : Nat) :
    OutsidePreserves c env b.start m z (copyPlace (z, 0) i) :=
  subtreeKept facts ready z hz _ (z, 0) (copyName i) rfl (Lineage.self _)

/-- A launch leaves each child's copy of a cell as `Cell.initialCopy` says. -/
theorem copyRoot (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m) {z : StrandId}
    {key : MemberKey} (starts : b.Starts z key) {i : Nat} {cl : Cell} (hi : b.cells[i]? = some cl) :
    b.start.store.root? (copyPlace (z, 0) i).root = cl.initialCopy := by
  obtain ⟨base, store, _, count, _, _, data⟩ := launchStep launch
  obtain ⟨path, present, mode, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, rest⟩ := launch
  have eq : z = b.frame.origin ++ [(base.counts b.frame.origin).started + key.index] := by
    rw [count, ← starts.1]
    exact starts.2.2.2.2.1
  have entry := List.getElem?_eq_getElem starts.2.2.2.1
  rw [data.1, eq]
  refine Launch.startedCopy base _ _ _ _ _ 0 b.entries entry ?_ ?_ hi
  · have check := names b.before b.starter.id ⟨path, b.start, step, rest⟩
      b.starter b.frame fs b.store evs _ present mode pending frames row
    have ok := Ordinary.checkedControl check
    simp only [Control.outsideCopies, Bool.and_eq_true] at ok
    intro arg mem
    have h := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ (List.getElem_mem starts.2.2.2.1)) arg mem
    simpa using h
  · intro name
    rw [store]
    refine PlaceFrame.missing (RootsExist.row (PlaceFrame.reached path).2.1 row) ?_
    intro ex
    simp only [Store.rootExists, (PlaceFrame.rowFrame row).1] at ex
    have used := ((FrameStep.inv_reaches path (FrameStep.inv_start c)).acts _
      (List.contains_iff_mem.mp ex)).2
    have lt := used _ _ (Lineage.self _)
    rw [count] at lt
    omega

/-- At the end of a child's run alone from the launch, its copy of a family is
still one keyed component with the default it started with, and the entry of a
part no member touched reads as that default. -/
theorem copyEntry (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m)
    (sound : b.Contributions c env T) {z : StrandId} {key : MemberKey} (starts : b.Starts z key)
    {u : Machine P} (path : StepsAlone c env.solo z (fun _ => True) b.start u) {x : CellPart}
    (hx : x.In b.cells) (family : x.sub ≠ []) (here : (z, 0) ∈ u.store.acts) :
    ∃ n w e, x.sub = [n, 0] ∧
      b.start.store.root? (copyPlace (z, 0) x.index).root = some (.owned (.keyed (.nil (.filled w)))) ∧
      u.store.root? (copyPlace (z, 0) x.index).root = some (.owned (.keyed e)) ∧
      e.numbers = .filled w ∧
      (¬ b.Touched c env x → e.get n = some (Sparse.absent (.filled w) n)) := by
  have inv : FrameStep.Inv b.start := FrameStep.inv_reaches (fromStart launch) (FrameStep.inv_start c)
  have valid := PlaceFrame.reached (fromStart launch)
  obtain ⟨initial, actual, run⟩ := sound z key starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, clean, _⟩ := run _ _ actual actual u path
  obtain ⟨n, sub⟩ := CopyEntries.entry_of hx family
  obtain ⟨cl, at_, _, fam, part⟩ := id hx
  have root := copyRoot names launch starts at_
  obtain ⟨w, init⟩ : ∃ w, cl.initialCopy = some (.owned (.keyed (.nil (.filled w)))) := by
    cases many : cl.elements with
    | none =>
      exfalso
      unfold CellPlaces.Part at part
      rw [show cl.places.elements = none from many] at part
      exact family part.2
    | some e =>
      cases kind : cl.family with
      | mark v => exact ⟨.hole, by simp [Cell.initialCopy, many, kind]⟩
      | op identity combine =>
        cases fill : EntryFill.of identity with
        | some w => exact ⟨w, by simp [Cell.initialCopy, many, kind, fill]⟩
        | none =>
          exfalso
          have none_ : cl.initialCopy = none := by simp [Cell.initialCopy, many, kind, fill]
          have said := initial x hx
          rw [fam, kind] at said
          have empty : b.start.store.get? (x.copy (z, 0)) = none := by
            show b.start.store.get? ⟨(copyPlace (z, 0) x.index).root, x.sub⟩ = none
            rw [sub]
            exact PlaceFrame.get?_root_other (fun v h => by rw [root, none_] at h; cases h) _ _
          rw [empty] at said
          cases said
  rw [init] at root
  have first : (z, 0) ∈ b.start.store.acts :=
    inv.bound (z, 0) (copyName x.index) (Option.isSome_iff_exists.mpr ⟨_, root⟩)
  have whole := CopyEntries.own_observe (x := copyPlace (z, 0) x.index) path inv valid rfl first here (by
    intro ev he a kind _
    cases h : a.place.covers (copyPlace (z, 0) x.index) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨x', hx', index, under⟩ := (clean ev he a kind).2 x.index hx.bound (ov_covers_iff.mp h).1.symm
      have above := (ov_covers_iff.mp (ov_covers_trans under h)).2
      exact CopyEntries.family_of hx hx' index family (List.prefix_nil.mp above))
  have shapes := congrArg Prod.snd whole
  have startValue : b.start.store.get? (copyPlace (z, 0) x.index) =
      some (.owned (.keyed (.nil (.filled w)))) := root
  simp only [Store.observe, startValue, Option.map_some] at shapes
  obtain ⟨value, got, shape⟩ := Option.map_eq_some_iff.mp shapes.symm
  obtain ⟨e, rfl, numbers⟩ := PlaceFrame.shape_map_inv (k := .filled w) shape
  have endRoot : u.store.root? (copyPlace (z, 0) x.index).root = some (.owned (.keyed e)) := got
  refine ⟨n, w, e, sub, root, endRoot, numbers, fun no => ?_⟩
  let p : Place := ⟨(copyPlace (z, 0) x.index).root, [n]⟩
  have same : b.start.store.get? p = u.store.get? p := by
    refine (PlaceFrame.observe_agrees _ _ p fun q hq => ?_).2 p (ov_covers_refl p)
    refine CopyEntries.own_observe path inv valid (ov_covers_iff.mp hq).1 first here ?_
    intro ev he a kind _
    cases h : a.place.covers q with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨x', hx', index, under⟩ := (clean ev he a kind).2 x.index hx.bound
        ((ov_covers_iff.mp h).1.symm.trans (ov_covers_iff.mp hq).1)
      obtain ⟨n', sub'⟩ := CopyEntries.entry_of hx' (CopyEntries.family_of hx hx' index family)
      have above : x'.sub <+: q.path := (ov_covers_iff.mp (ov_covers_trans under h)).2
      have mine : [n] <+: q.path := (ov_covers_iff.mp hq).2
      rw [sub'] at above
      obtain ⟨l, eq⟩ := above
      obtain ⟨l', eq'⟩ := mine
      have key' : n' = n := by
        rw [← eq] at eq'
        exact (List.cons.inj eq').1.symm
      have eqx : x' = x := hx'.same hx index (l := []) (l' := []) (by
        rw [sub', sub, key']
        exact List.prefix_refl _)
      rw [eqx] at under
      exact no ⟨z, key, u, starts.2.2.2.2.2.2, starts.2.2.2.2.2.1, path, ev, he, a, kind, under⟩
  rw [CopyEntries.get_entry root, CopyEntries.get_entry endRoot] at same
  have start : (Sparse.nil (.filled w)).get n = some (Sparse.absent (.filled w) n) :=
    CopyEntries.get_unstored rfl
  rw [start] at same
  obtain ⟨v, hv, eq⟩ := Option.map_eq_some_iff.mp same.symm
  rw [hv, Held.owned.inj eq]

/-- A part of a family that no member touched, or whose entry the copy does not
store, reads at the end of a child's run as it did at the launch. -/
theorem copyIdle (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m)
    (sound : b.Contributions c env T) {z : StrandId} {key : MemberKey} (starts : b.Starts z key)
    {u : Machine P} (path : StepsAlone c env.solo z (fun _ => True) b.start u) {x : CellPart}
    (hx : x.In b.cells) (family : x.sub ≠ []) (here : (z, 0) ∈ u.store.acts)
    (quiet : ¬ b.Touched c env x ∨
      ∀ n, x.sub = [n, 0] → n ∉ u.store.storedKeys (copyPlace (z, 0) x.index)) :
    u.store.get? (x.copy (z, 0)) = x.family.initialCopy := by
  obtain ⟨n, w, e, sub, root, got, numbers, untouched⟩ :=
    copyEntry names launch sound starts path hx family here
  have entry : e.get n = some (Sparse.absent (.filled w) n) := by
    rcases quiet with no | free
    · exact untouched no
    · have away := free n sub
      have value : u.store.get? (copyPlace (z, 0) x.index) = some (.owned (.keyed e)) := got
      simp only [Store.storedKeys, value] at away
      have h := CopyEntries.get_unstored (Classical.not_not.mp fun h => away (CopyEntries.mem_keys.mpr h))
      rwa [numbers] at h
  have start : (Sparse.nil (.filled w)).get n = some (Sparse.absent (.filled w) n) :=
    CopyEntries.get_unstored rfl
  have said := (sound z key starts.2.2.2.2.2.2 starts.2.2.2.2.2.1).1 x hx
  rw [← said]
  show u.store.get? ⟨(copyPlace (z, 0) x.index).root, x.sub⟩ =
    b.start.store.get? ⟨(copyPlace (z, 0) x.index).root, x.sub⟩
  rw [sub, CopyEntries.get_payload got, CopyEntries.get_payload root, entry, start]

/-- A part of a family whose entry a child's copy stores was touched. -/
theorem copyTouched (names : CopiesUnnamedIn c env m) (launch : b.Occurs c env m)
    (sound : b.Contributions c env T) {z : StrandId} {key : MemberKey} (starts : b.Starts z key)
    {u : Machine P} (path : StepsAlone c env.solo z (fun _ => True) b.start u) {x : CellPart}
    (hx : x.In b.cells) {n : Nat} (sub : x.sub = [n, 0])
    (stored : n ∈ u.store.storedKeys (copyPlace (z, 0) x.index)) : b.Touched c env x := by
  apply Classical.byContradiction
  intro no
  have inv : FrameStep.Inv u := FrameStep.inv_reaches path.reaches
    (FrameStep.inv_reaches (fromStart launch) (FrameStep.inv_start c))
  have here : (z, 0) ∈ u.store.acts := by
    refine inv.bound (z, 0) (copyName x.index) ?_
    show (u.store.get? (copyPlace (z, 0) x.index)).isSome = true
    cases h : u.store.get? (copyPlace (z, 0) x.index) with
    | none => simp [Store.storedKeys, h] at stored
    | some _ => rfl
  obtain ⟨n', w, e, sub', _, got, numbers, untouched⟩ :=
    copyEntry names launch sound starts path hx (by rw [sub]; simp) here
  obtain rfl := (List.cons.inj (sub.symm.trans sub')).1
  have value : u.store.get? (copyPlace (z, 0) x.index) = some (.owned (.keyed e)) := got
  simp only [Store.storedKeys, value] at stored
  exact CopyEntries.get_stored numbers (CopyEntries.mem_keys.mp stored) (untouched no)

/-- Each child is new at this launch. Even an old strand whose identity
extends that of a child would have reserved the child's number already. -/
private theorem initialRecord (wait : MemberWaiting c env m y k st b ids n)
    {z : StrandId} (hz : z ∈ ids) {x : Strand P} (hx : x ∈ b.start.strands)
    (below : z <+: x.id) :
    JoinWrites.Blank x ∧ x.reach.holding = b.starter.reach.holding := by
  obtain ⟨base, _, _, _, old, _, data⟩ := launchStep wait.launch
  obtain ⟨j, _, eq⟩ := (installedAt wait).2.2.2.allocated z hz
  change z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] at eq
  have fresh : ∀ t ∈ b.before.strands, ¬ z <+: t.id := by
    intro t ht pre
    rw [eq] at pre
    have used := (FrameStep.inv_reaches wait.launch.1 (FrameStep.inv_start c)).ids t ht _ _ pre
    omega
  rw [data.2.2.1] at hx
  rcases JoinWrites.setMem hx with rfl | prior
  · exact (fresh b.starter (List.mem_of_find?_eq_some wait.launch.2.1) below).elim
  · have added := (JoinWrites.startLog (W := fun _ => True) base b.starter.id b.frame.origin
      (b.before.counts b.frame.origin).sites b.cells b.starter.reach 0 b.entries).2 x prior
    obtain ⟨blank, holding, _⟩ := added.resolve_left (fun h => fresh x (old ▸ h) below)
    exact ⟨blank, holding⟩

/-- An object the statement around the site holds keeps the handle of
that statement. -/
private theorem heldCounted (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u : Machine P}
    (state : Lineage.State c env m u) (here : u.strand? y = some st)
    (through : PassesThrough c env m u) {o : ObjId} {ob : Obj}
    (look : u.obj? o = some ob) (live : ob.live = true)
    (held : o ∈ b.starter.reach.holding) : ob.handles ≠ 0 := by
  intro zero
  rw [← (installedAt ready.wait).2.2.1] at held
  obtain ⟨holder, mem, _, has⟩ := state.holder (Lineage.lookupSelf here) ready.running o held
  have counted := facts.faithful.counted u through o ob look live
  have present : holder ∈ u.strands.filter (fun t => t.holding.contains o || t.mode.begun o) :=
    List.mem_filter.mpr ⟨mem, by simp [has]⟩
  have positive := List.length_pos_of_mem present
  unfold handlesHeld at counted
  omega

/-- A pending end of life cannot queue a release of a target, nor of the
state of an object the statement around the site holds, which still has
that statement's handle. -/
private theorem zeroApart (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u : Machine P}
    (state : Lineage.State c env m u) (here : u.strand? y = some st)
    (through : PassesThrough c env m u) {o : ObjId} {ob : Obj}
    (look : u.obj? o = some ob) (live : ob.live = true) (zero : ob.handles = 0) :
    JoinWrites.Released c env b ⟨ob.kind.root o, []⟩ := by
  refine ⟨?_, ob.kind, o, rfl,
    fun _ held => heldCounted facts ready state here through look live held zero⟩
  intro cl hc eq
  obtain ⟨ord, holds⟩ := targetKind (facts.sites b ready.wait.launch).1 hc
  have root : (b.starter.reached cl.cell).root = ob.kind.root o := eq.symm
  cases kind : ob.kind with
  | frozen | word => rw [root, kind] at ord; cases ord
  | shared =>
    exact heldCounted facts ready state here through look live
      (holds o (by rw [root, kind]; rfl)) zero

private theorem branchStep (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P} {src : StepSource}
    (path : Reaches c env b.start u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (goods : JoinWrites.Goods (JoinWrites.Released c env b) ids u)
    {z : StrandId} (hz : z ∈ ids) (below : z <+: src.concerns)
    {t : Strand P} (get : u.strand? src.concerns = some t) :
    JoinWrites.Log (JoinWrites.Fits (JoinWrites.Released c env b) z t.reach) u.trace v.trace ∧
      ∀ x ∈ v.strands, x ∈ u.strands ∨ JoinWrites.Good (JoinWrites.Released c env b) z x := by
  have tail := Reaches.step _ _ _ src step rest
  have here := starterAt ready path tail
  have before := Lineage.append (fromStart ready.wait.launch) path
  have steps := preserves facts ready.live
  have state := steps.state ⟨before, tail⟩
  have adv := steps u v src before step rest state
  obtain ⟨a, ha, active, clear⟩ := adv.stepping
  cases Option.some.inj (get.symm.trans ha)
  have tid := Lineage.foundId get
  have underZ : z <+: t.id := by rw [tid]; exact below
  have mem := List.mem_of_find?_eq_some get
  have good := goods t mem z hz underZ
  have takes : stepBy c env u t.id = some v := by
    rw [tid]
    cases src with
    | strand => exact step
    | terminate =>
      obtain ⟨_, ended, _⟩ := stepAt_terminate step
      rw [Lineage.openOfReaches rest ready.live] at ended
      cases ended
    | host s =>
      change u.strand? s = some t at get
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold produceStep at step
      rw [get] at step
      rcases good.mode with run | ⟨_, _, _, join, _⟩
      · simp [run] at step
      · simp [join] at step
  have turn : Lineage.Turn c env m u v t :=
    ⟨state, before, .inl takes, rest, Lineage.lookupSelf get, active, clear⟩
  have member : t.member = true := good.member
  have ok := turn.ok
  have resources := (facts.resources u turn.path _ mem member).2
  obtain ⟨_, _, raw⟩ := stepBy_next takes
  refine JoinWrites.stepMoves turn.get (Lineage.openOfReaches tail ready.live) active
    (stepStrand_next_shape raw).2.2 ?_ takes
  refine ⟨good, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have frame := ok.stack.frame f hf
    exact ⟨Lineage.chain underZ frame.owner.under, frame.origin⟩
  · intro f fs store events ctl mode pending frames row
    refine ⟨facts.faithful.names u t.id (turn.taken mode) _ _ _ _ _ _ turn.get mode pending frames row, ?_⟩
    cases wait : ctl.waits with
    | false => rfl
    | true =>
      have ctx := turn.contextOfWait facts.faithful.sites facts.permitted mode pending frames row wait
      rw [member] at ctx
      cases ctx
  · intro o r ps ob hp look
    rw [hp] at resources
    obtain ⟨_, ob', _, found, live, zero, _⟩ := resources
    cases Option.some.inj (look.symm.trans found)
    exact zeroApart facts ready state here turn.path found live zero
  · intro js cells next mode i hi
    obtain ⟨_, j, eq⟩ := (ok.joining _ _ _ mode).1 i hi
    have sub : t.origin <+: i := by rw [eq]; exact ⟨[j], rfl⟩
    have down := Lineage.chain underZ (Lineage.chain ok.owner.under sub)
    intro x found
    exact (goods x (List.mem_of_find?_eq_some found) z hz
      (by rw [Lineage.foundId found]; exact down)).result

/-- When a step first places a record below an existing child, the
stepping strand was already below it. Recreating the child itself would
require the suspended starter to step. -/
private theorem keepGoods (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P} {src : StepSource}
    (path : Reaches c env b.start u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (goods : JoinWrites.Goods (JoinWrites.Released c env b) ids u) :
    JoinWrites.Goods (JoinWrites.Released c env b) ids v := by
  intro x hx z hz below
  by_cases old : x ∈ u.strands
  · exact goods x old z hz below
  have tail := Reaches.step _ _ _ _ step rest
  have here := starterAt ready path tail
  have before := Lineage.append (fromStart ready.wait.launch) path
  have steps := preserves facts ready.live
  have state := steps.state ⟨before, tail⟩
  obtain ⟨t, get, _⟩ := (steps u v src before step rest state).stepping
  have sub : z <+: src.concerns := by
    rcases (JoinWrites.newStrands step x hx).resolve_left old with eq | ⟨j, eq⟩
    · rw [← eq]; exact below
    rw [eq] at below
    rcases Lineage.lastChild below with pre | same
    · obtain ⟨_, key, _, born, fresh, _⟩ := ready.wait.children z hz
      obtain ⟨child, found, _⟩ := state.taken z key
        ⟨membersKept (fromStart ready.wait.launch) path _ born, (startsAt ready.wait born fresh).2.2.1⟩
      have h : u.originOf src.concerns = t.origin := by simp [Machine.originOf, get]
      rw [h] at pre
      rw [← Lineage.foundId get]
      exact (state.get get).owner.longest z ⟨child, found⟩ pre
    · obtain ⟨i, _, allocated⟩ := (installedAt ready.wait).2.2.2.allocated z hz
      have origin := (Lineage.sameEdge (same.symm.trans allocated)).1
      exact (notStarterSource facts ready path step rest
        (launchOrigin state here (installedAt ready.wait).2.1 ready.wait.launch get origin)).elim
  exact ((branchStep facts ready path step rest goods hz sub get).2 x hx).resolve_left old

private theorem recordsAt (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u : Machine P}
    (path : Reaches c env b.start u) (rest : Reaches c env u m) : JoinWrites.Goods (JoinWrites.Released c env b) ids u := by
  have init : JoinWrites.Goods (JoinWrites.Released c env b) ids b.start :=
    fun _ hx _ hz sub => (initialRecord ready.wait hz hx sub).1.good
  suffices ∀ a d, Reaches c env a d → Reaches c env b.start a → Reaches c env d m →
      JoinWrites.Goods (JoinWrites.Released c env b) ids a → JoinWrites.Goods (JoinWrites.Released c env b) ids d from
    this _ _ path (.refl _) rest init
  intro a d run pre post goods
  induction run with
  | refl => exact goods
  | step a v d s step later ih =>
    exact ih (pre.tail step) post (keepGoods facts ready pre step (Lineage.append later post) goods)

/-- The starter is still waiting. Even a step on an in-order frame
below it therefore belongs to one of the listed branches. -/
theorem branchOfStep (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P} {src : StepSource}
    (path : Reaches c env b.start u)
    (step : stepAt c env u src = some v) (rest : Reaches c env v m)
    (inside : y <+: u.originOf src.concerns) :
    ∃ t, u.strand? src.concerns = some t ∧ t.completed = false ∧
      ∃ z ∈ ids, z <+: src.concerns ∧ z <+: u.originOf src.concerns ∧
        Inherits z b.cells b.starter.reach.redirect t.reach.redirect := by
  have before := Lineage.append (fromStart ready.wait.launch) path
  have tail := Reaches.step _ _ _ _ step rest
  have steps := preserves facts ready.live
  have state := steps.state ⟨before, tail⟩
  have adv := steps u v src before step rest state
  have here := starterAt ready path tail
  obtain ⟨t, get, active, _⟩ := adv.stepping
  have org : u.originOf src.concerns = t.origin := by simp [Machine.originOf, get]
  have yt := (state.get get).owner.longest y ⟨st, here⟩ (org ▸ inside)
  have ne : t.id ≠ y := by rw [Lineage.foundId get]; exact notStarterSource facts ready path step rest
  have last := steps.state (show PassesThrough c env m m from ⟨facts.reached, .refl _⟩)
  have member := last.member ready.wait.current ⟨ready.member, ready.taken⟩
  have reach := (installedAt ready.wait).2.2.1
  obtain ⟨z, hz, pre, _, inherits⟩ :=
    under state here ready.wait.waiting reach member (Lineage.lookupSelf get) active yt ne
  have sub : z <+: src.concerns := by rw [← Lineage.foundId get]; exact pre
  exact ⟨t, get, active, z, hz, sub, Lineage.chain sub (adv.origin state), inherits⟩

theorem waitingFrames (wait : MemberWaiting c env m y k st b ids n) :
    st.frames = b.starter.frames :=
  (installedAt wait).2.1

/-- Counts change only at the origin of a step, including host production. -/
theorem waitingCounts (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) (o : StrandId) (inside : y <+: o)
    (away : ∀ z ∈ ids, ¬ z <+: o) : m.counts o = b.start.counts o := by
  suffices ∀ u v, Reaches c env u v → Reaches c env b.start u → Reaches c env v m →
      v.counts o = u.counts o from
    this _ _ ready.wait.launch.2.2.2.2.2.2.2.2 (.refl _) (.refl _)
  intro u v run
  induction run with
  | refl => intros; rfl
  | step a d e src step later ih =>
    intro pre post
    refine (ih (pre.tail step) post).trans ?_
    have reached := Lineage.append (fromStart ready.wait.launch) pre
    apply (frameRecords C P c env a d src reached step).2.2.1 o
    intro eq
    subst o
    obtain ⟨_, _, _, z, hz, _, branch, _⟩ :=
      branchOfStep facts ready pre step (Lineage.append later post) inside
    exact away z hz branch

/-- A change within the launch has a write in the endpoint's trace.
Its activation cannot have changed, since the target predates every
child. A write through inherited redirects must be above the target. -/
private theorem internal (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {cl : CellPart} (hc : b.Uses c env cl)
    (u v : Machine P) (src : StepSource) (path : Reaches c env b.start u)
    (step : stepAt c env u src = some v) (rest : Reaches c env v m)
    (inside : y <+: u.originOf src.concerns)
    (diff : ¬ PlaceAgrees u.store v.store (b.starter.reached cl.cell)) :
    Change V den m b ids (b.starter.reached cl.cell) (u.originOf src.concerns) := by
  obtain ⟨t, get, active, z, hz, sub, branch, front, redirects, maps, own⟩ :=
    branchOfStep facts ready path step rest inside
  have launch := ready.wait.launch
  have before := Lineage.append (fromStart launch) path
  have onPath := Ordinary.onPath facts (Ordinary.advances facts ready.live)
  have during := onPath.step u v src before step rest
  have footprint : InFootprint u v (b.starter.reached cl.cell) :=
    Classical.byContradiction fun h => diff (memberPlaceFrame _ _ c env u v src _ before step h)
  rcases footprint with ⟨e, he, a, kind, write, over⟩ | ⟨act, name, root, changed⟩
  case inr =>
    exact (older facts ready.wait hc z hz act name root
      (Lineage.chain branch (during.acts act changed).1)).elim
  have same : a.place.root = (b.starter.reached cl.cell).root := by
    apply Classical.byContradiction
    intro unequal
    rw [ov_overlaps_of_root unequal] at over
    cases over
  obtain ⟨origin, i, record⟩ := during.recorded e he
  have members := membersKept (fromStart launch) launch.2.2.2.2.2.2.2.2
  by_cases mine : OwnRoot z a.place.root
  · obtain ⟨_, key, _, born, fresh, _⟩ := ready.wait.children z hz
    exact ⟨z, key, a, hz, startsAt ready.wait born fresh, branch, Or.inl mine, write,
      Or.inl ⟨mine, same⟩⟩
  have tail := Reaches.step _ _ _ _ step rest
  have log := (branchStep facts ready path step rest (recordsAt facts ready path tail) hz sub get).1
  have checked := JoinWrites.Log.events (u := u) (v := v) log he
  rw [kind] at checked
  have fits : JoinWrites.Fits (JoinWrites.Released c env b) z t.reach a.place := checked
  have named := fits.resolve_right (fun h => (h.resolve_left mine).1 cl hc same)
  obtain ⟨q, plain, hit⟩ := named
  have steps := preserves facts ready.live
  have state := steps.state ⟨before, tail⟩
  have last := steps.state (show PassesThrough c env m m from ⟨facts.reached, .refl _⟩)
  have reach := (installedAt ready.wait).2.2.1
  have inner := (shaped state (Lineage.lookupSelf get) active).1
  rw [redirects] at inner hit
  have outer := (shaped last (Lineage.lookupSelf ready.wait.current) ready.running).1
  rw [reach] at outer
  obtain ⟨ord, held⟩ := targetKind (facts.sites b launch).1 hc
  have program : m.objectReleaseAt i = false := by
    apply Ordinary.notCleanup record kind (same.symm ▸ ord)
    intro o root
    have hold := held o (same.symm.trans root)
    rw [← reach] at hold
    exact (onPath.point m ⟨facts.reached, .refl _⟩).live st
      (List.mem_of_find?_eq_some ready.wait.current) ready.running o hold
  refine changeOfAccess facts ready.wait hc.1 hz branch members record kind origin program write over
    plain hit inner outer maps ?_
  intro x hx eq
  exact mine ((eq.trans same.symm) ▸ own x hx)

/-- A program access of a step below the waiting starter between the launch
and the join belongs to one child's branch, is covered by that child's view,
and is at a root the child owns or away from every cell. A release at an
object's whole root is no ordinary access the statement around the site
holds. -/
theorem actualAccess (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P} {src : StepSource}
    (path : Reaches c env b.start u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (inside : y <+: u.originOf src.concerns)
    {e : Event} (he : e ∈ stepEvents u v) {d : Access} (kind : e.kind = .access d)
    (ord : OrdinaryRoot d.place.root)
    (held : ∀ o, d.place.root = .state o → o ∈ b.starter.reach.holding) :
    ∃ z ∈ ids, ∃ key, b.Starts z key ∧ z <+: u.originOf src.concerns ∧
      AccessCovered V den m z key d ∧
      (OwnRoot z d.place.root ∨ ∀ cl ∈ b.cells, cl.places.covers d.place ≠ true) := by
  obtain ⟨t, get, active, z, hz, sub, branch, front, redirects, maps, _⟩ :=
    branchOfStep facts ready path step rest inside
  have launch := ready.wait.launch
  have before := Lineage.append (fromStart launch) path
  have onPath := Ordinary.onPath facts (Ordinary.advances facts ready.live)
  have during := onPath.step u v src before step rest
  obtain ⟨origin, i, record⟩ := during.recorded e he
  have members := membersKept (fromStart launch) launch.2.2.2.2.2.2.2.2
  obtain ⟨_, key, _, born, fresh, _⟩ := ready.wait.children z hz
  have starts := startsAt ready.wait born fresh
  have reach := (installedAt ready.wait).2.2.1
  have program : m.objectReleaseAt i = false := by
    apply Ordinary.notCleanup record kind ord
    intro o root
    have hold := held o root
    rw [← reach] at hold
    exact (onPath.point m ⟨facts.reached, .refl _⟩).live st
      (List.mem_of_find?_eq_some ready.wait.current) ready.running o hold
  have cov := facts.faithful.covered i e d z key record kind program (members _ born)
    starts.2.2.1 (origin.symm ▸ branch)
  refine ⟨z, hz, key, starts, branch, cov, ?_⟩
  by_cases mine : OwnRoot z d.place.root
  · exact .inl mine
  right
  have tail := Reaches.step _ _ _ _ step rest
  have log := (branchStep facts ready path step rest (recordsAt facts ready path tail) hz sub get).1
  have checked := JoinWrites.Log.events (u := u) (v := v) log he
  rw [kind] at checked
  have fits : JoinWrites.Fits (JoinWrites.Released c env b) z t.reach d.place := checked
  rcases fits with named | owned | ⟨_, obKind, o, eq, notHeld⟩
  · obtain ⟨q, _, hit⟩ := named
    have steps := preserves facts ready.live
    have state := steps.state ⟨before, tail⟩
    have inner := (shaped state (Lineage.lookupSelf get) active).1
    rw [redirects] at inner hit
    intro cl hc
    obtain ⟨dest, mem⟩ := maps cl hc
    rw [hit]
    exact awayFromCells inner ⟨dest, List.mem_append.mpr (.inl mem)⟩
      (Ordinary.originalCell facts.faithful.names launch cl hc)
  · exact (mine owned).elim
  · exfalso
    rw [eq] at ord held
    cases obKind with
    | frozen | word => simp [ObjKind.root, OrdinaryRoot] at ord
    | shared => exact notHeld rfl (held o rfl)

/-- Split the isolated trace at each step. In particular, equal lookups
of an empty slot would not alone imply that the slot still exists. -/
private theorem soloFrame {z : StrandId} {start u : Machine P}
    (valid : PlaceFrame.Valid start)
    (acts : ∀ a d, StepsAlone c env z (fun _ => True) start a → stepBy c env a z = some d →
      ∀ i name, p.root = .binding i name → (i ∈ a.store.acts ↔ i ∈ d.store.acts))
    (path : StepsAlone c env z (fun _ => True) start u)
    (clear : ∀ e ∈ stepEvents start u, ∀ a, e.kind = .access a → a.place.overlaps p = false) :
    PlaceAgrees u.store start.store p := by
  have frame : ∀ x v, StepsAlone c env z (fun _ => True) x v →
      StepsAlone c env z (fun _ => True) start x → PlaceFrame.Valid x →
      ∃ es, v.trace.toList = x.trace.toList ++ es ∧
        ((∀ e ∈ es, ∀ a, e.kind = .access a → a.place.overlaps p = false) →
          PlaceAgrees x.store v.store p) := by
    intro x v steps pre good
    induction steps with
    | refl => exact ⟨[], (List.append_nil _).symm, fun _ => PlaceFrame.same _ _⟩
    | step a d v _ step _ ih =>
      have progress := PlaceFrame.step (src := .strand z) good step
      obtain ⟨head, first, _⟩ := progress.2.2.2
      obtain ⟨tail, last, kept⟩ := ih (pre.trans (.step _ _ _ trivial step (.refl _))) progress.valid
      refine ⟨head ++ tail, by rw [last, first, List.append_assoc], ?_⟩
      intro clean
      refine PlaceFrame.chain (PlaceFrame.Progress.finish progress ?_)
        (kept fun e he => clean e (List.mem_append_right _ he))
      rintro (⟨e, he, access, kind, _, over⟩ | ⟨i, name, root, diff⟩)
      · unfold stepEvents at he
        rw [first, show a.trace.size = a.trace.toList.length by simp, List.drop_left] at he
        rw [clean e (List.mem_append_left _ he) access kind] at over
        cases over
      · exact diff (acts _ _ pre step i name root)
  obtain ⟨es, trace, kept⟩ := frame _ _ path (.refl _) valid
  unfold stepEvents at clear
  rw [trace, show start.trace.size = start.trace.toList.length by simp, List.drop_left] at clear
  exact reverse (kept clear)

/-- The key of a child's position is the one its launch gives it: no
membership of the child's strand predates the launch, which reserves the
strand's number. -/
theorem childKey (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {z : StrandId} (hz : z ∈ ids)
    {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) : b.Starts z key := by
  obtain ⟨_, _, _, _, _, _, born, _⟩ := position.birth
  refine startsAt ready.wait born fun old => ?_
  have launch := ready.wait.launch
  have tail : Reaches c env b.before m :=
    .step _ _ _ (.strand b.starter.id) launch.2.2.2.2.2.2.2.1 launch.2.2.2.2.2.2.2.2
  have state := (preserves facts ready.live).state
    (show PassesThrough c env m b.before from ⟨launch.1, tail⟩)
  have used := state.records z key old
  obtain ⟨j, _, eq⟩ := (installedAt ready.wait).2.2.2.allocated z hz
  change z = b.frame.origin ++ [(b.before.counts b.frame.origin).started + j] at eq
  have lt := used b.frame.origin ((b.before.counts b.frame.origin).started + j)
    (by rw [eq]; exact Lineage.self _)
  omega

/-- The completed strand inherited the starter's holding at the actual
launch. The comparison transports it to the child's solo return. -/
theorem childHolding (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {z : StrandId} (hz : z ∈ ids)
    {key : MemberKey} {child t : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) (seen : u.strand? z = some t) :
    t.reach.holding = b.starter.reach.holding := by
  have launch := ready.wait.launch
  obtain ⟨_, _, _, _, _, _, listed, taken⟩ := position.birth
  have reach := fromStart launch
  have steps := preserves facts ready.live
  have rest := launch.2.2.2.2.2.2.2.2
  have start := steps.state (show PassesThrough c env m b.start from ⟨reach, rest⟩)
  obtain ⟨x, get, member⟩ := start.taken z key ⟨listed, taken⟩
  have holds := (initialRecord ready.wait hz (List.mem_of_find?_eq_some get)
    (by rw [Lineage.foundId get]; exact Lineage.self z)).2
  obtain ⟨r, lookup, keep⟩ := (steps.interval reach start rest (.refl _)).2.strand _ _ get
  rw [position.strand] at lookup
  cases lookup
  obtain ⟨t', found, control, _⟩ := position.control
  rw [seen] at found
  cases found
  rw [← control.2.2.1, keep.inheritReach member]
  exact holds

/-- A step of a child's run alone from the launch begins or ends no
activation outside the child's subtree. -/
theorem soloActs (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {z : StrandId} (hz : z ∈ ids)
    {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ a d, StepsAlone c env.solo z (fun _ => True) b.start a → stepBy c env.solo a z = some d →
      ∀ i : ActId, ¬ z <+: i.1 → (i ∈ a.store.acts ↔ i ∈ d.store.acts) := by
  have launch := ready.wait.launch
  have starts := childKey facts ready hz position
  have reach := fromStart launch
  have unbarred := MemberSite.unbarred launch facts.faithful.sites facts.permitted starts.2.2.2.1
  have proved : J.obligations ((V key.origin key.site).member key.index) = .proved := by
    rw [starts.2.1, starts.1]
    cases h : J.obligations ((V b.frame.origin (b.before.counts b.frame.origin).sites).member
        key.index) <;> first | rfl | simp [Member.barred, h] at unbarred
  have sound := facts.obligations _ _ _ position.birth proved
  intro a d pre step
  exact PlaceSource.soloActivations launch starts
    (fun w path => ObjectPlaces.originAlong reach path.reaches z)
    (fun w path => (sound w path).2.1) pre step

/-- The completed strand inherited the starter's holding at the actual
launch. The comparison transports it to the child's solo return. -/
private theorem solo (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {cl : CellPart} (hc : b.Uses c env cl)
    {z : StrandId} (hz : z ∈ ids) {key : MemberKey} {child t : Strand P} {u : Machine P}
    (h : Returned c env T m b z key child u) (seen : u.strand? z = some t) :
    t.reach.holding = b.starter.reach.holding ∧
      PlaceAgrees u.store b.start.store (b.starter.reached cl.cell) := by
  refine ⟨childHolding facts ready hz h.position seen, ?_⟩
  refine soloFrame (PlaceFrame.reached (fromStart ready.wait.launch)) ?_ h.position.alone
    (fun e he a ha => h.clear e he a ha cl hc.1)
  intro a d pre step act name root
  exact soloActs facts ready hz h.position a d pre step act
    (older facts ready.wait hc z hz act name root)

/-- At its return a child's copy of a part that no member touched, or whose entry
the copy does not store, holds what it started with. -/
private theorem idleReturn (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {z : StrandId} (hz : z ∈ ids) {key : MemberKey}
    {child : Strand P} {u : Machine P} (h : Returned c env T m b z key child u) {x : CellPart}
    (hx : x.In b.cells) (family : x.sub ≠ [])
    (quiet : ¬ b.Touched c env x ∨
      ∀ n, x.sub = [n, 0] → n ∉ u.store.storedKeys (copyPlace (z, 0) x.index)) :
    u.store.get? (x.copy (z, 0)) = x.family.initialCopy := by
  have launch := ready.wait.launch
  by_cases here : (z, 0) ∈ u.store.acts
  · exact copyIdle facts.faithful.names launch (facts.sites b launch).2
      (childKey facts ready hz h.position) h.position.alone hx family here quiet
  · have inv : FrameStep.Inv u := FrameStep.inv_reaches h.position.alone.reaches
      (FrameStep.inv_reaches (fromStart launch) (FrameStep.inv_start c))
    have empty : u.store.root? (copyPlace (z, 0) x.index).root = none := by
      cases got : u.store.root? (copyPlace (z, 0) x.index).root with
      | none => rfl
      | some _ => exact absurd (inv.bound (z, 0) (copyName x.index)
          (Option.isSome_iff_exists.mpr ⟨_, got⟩)) here
    obtain ⟨n, sub⟩ := CopyEntries.entry_of hx family
    have none_ : u.store.get? (x.copy (z, 0)) = none := by
      show u.store.get? ⟨(copyPlace (z, 0) x.index).root, x.sub⟩ = none
      rw [sub]
      exact PlaceFrame.get?_root_other (fun v got => by rw [empty] at got; cases got) _ _
    rw [none_]
    cases kind : x.family with
    | mark v => rfl
    | op identity combine =>
      have left := h.leaves x hx
      rw [kind] at left
      obtain ⟨d, _, eq, _⟩ := left
      rw [none_] at eq
      cases eq

private theorem inputs (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) : JoinAvailable c env T m y st b ids := by
  have wait := ready.wait
  have targets := (facts.sites b wait.launch).1
  have sound := (facts.sites b wait.launch).2
  have names := facts.faithful.names
  obtain ⟨yid, yframes, yreach, installed⟩ := installedAt wait
  have frame : ∃ fs, st.frames = b.frame :: fs := by
    rw [yframes]
    exact wait.launch.2.2.2.2.1
  have members := membersKept (fromStart wait.launch) wait.launch.2.2.2.2.2.2.2.2
  have resources : m.exhausted env = false := by
    simp [Machine.exhausted]
    exact fun x _ _ => facts.inexhaustible x.id x.steps
  have copiesAt : ∀ z ∈ ids, ∀ {key : MemberKey} {child : Strand P} {u : Machine P},
      Returned c env T m b z key child u → ∀ i, PlaceAgrees m.store u.store (copyPlace (z, 0) i) := by
    intro z hz key child u h i
    obtain ⟨t, _, _, compare⟩ := h.position.control
    exact compare _ (by trivial) (copiesKept facts ready z hz i)
  have keysAt : ∀ z ∈ ids, ∀ {key : MemberKey} {child : Strand P} {u : Machine P},
      Returned c env T m b z key child u → ∀ i,
        m.store.storedKeys (copyPlace (z, 0) i) = u.store.storedKeys (copyPlace (z, 0) i) := by
    intro z hz key child u h i
    simp only [Store.storedKeys, atPlace (copiesAt z hz h i)]
  have partAt : ∀ z ∈ ids, ∀ {key : MemberKey} {child : Strand P} {u : Machine P},
      Returned c env T m b z key child u → ∀ x : CellPart,
        m.store.get? (x.copy (z, 0)) = u.store.get? (x.copy (z, 0)) := by
    intro z hz key child u h x
    exact (copiesAt z hz h x.index).2 _ (ov_covers_iff.mpr ⟨rfl, List.nil_prefix⟩)
  refine ⟨ready.live, resources, wait.current, yid, ready.running,
    wait.pending, wait.waiting, frame, yreach, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Strand.reached, yreach] using targets.1
  · intro cl hc
    have outside : OutsidePreserves c env b.start m y (b.starter.reached cl.cell) :=
      ready.targets cl hc _ (writeAt _ _)
    have same := protectedTarget facts wait.launch members outside (internal facts ready hc)
      (targetKind targets hc).1.not_frozen (by
        intro z hz kept
        obtain ⟨key, child, u, h⟩ := returned facts ready z hz
        obtain ⟨t, seen, _, compare⟩ := h.position.control
        obtain ⟨holds, intact⟩ := solo facts ready hc hz h seen
        exact PlaceFrame.chain (compare _ (targetStorage targets hc holds) kept) intact)
    have bound : PlaceAgrees b.start.store b.store (b.starter.reached cl.cell) :=
      installed.bound _ (childFree facts wait hc)
    have agree := PlaceFrame.chain same bound
    have law := (partLawful facts wait.launch cl hc.1).1
    have contents := targetHolds facts wait.launch hc
    simp only [Strand.reached, Strand.writes, yreach]
    refine ⟨law, ?_, agree, childFree facts wait hc, ?_⟩
    · rw [← atPlace agree] at contents
      exact contents
    · intro a ha
      apply defined _ ((targets.2 cl hc).2 a ha).2.1
      rw [atTarget ha]
      exact agree
  · intro cl hc
    obtain ⟨_, paused⟩ := wait.paused
    have current : m.strand? b.starter.id = some st := paused.id.symm ▸ wait.current
    have typed := (partLawful facts wait.launch cl hc.1).2.2 m st ids ⟨facts.reached, .refl _⟩
      current yframes yreach wait.waiting
    cases family : cl.family with
    | op => exact typed
    | mark v =>
      have mark := (targets.2 cl hc).1
      rw [family] at mark
      exact typed v mark.1
  · intro x hx
    have in_ := joinedParts_in hx
    refine ⟨in_, ?_⟩
    rcases CopyEntries.joined_stored hx with one | ⟨n, sub, a, ha, stored⟩
    · exact .inl one
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      obtain ⟨key, child, u, h⟩ := returned facts ready z hz
      rw [keysAt z hz h] at stored
      exact .inr (copyTouched names wait.launch sound (childKey facts ready hz h.position)
        h.position.alone in_ sub stored)
  · intro x hx out z hz
    obtain ⟨key, child, u, h⟩ := returned facts ready z hz
    have family : x.sub ≠ [] := fun one => out (CopyEntries.stored_joined hx (.inl one))
    rw [partAt z hz h x]
    refine idleReturn facts ready hz h hx family (.inr fun n sub stored => out ?_)
    rw [← keysAt z hz h] at stored
    exact CopyEntries.stored_joined hx (.inr ⟨n, sub, _, List.mem_map.mpr ⟨z, hz, rfl⟩, stored⟩)
  · intro z hz
    obtain ⟨key, child, u, h⟩ := returned facts ready z hz
    refine ⟨child, key, u, h.done, h.result, h.newKey, h.position, ?_⟩
    intro x hx
    have eq := partAt z hz h x
    refine ⟨eq, ?_⟩
    rw [eq]
    apply typedCopy (partLawful facts wait.launch x hx).1 _ (h.leaves x hx)
    intro v family value
    have used : b.Uses c env x := by
      refine ⟨hx, ?_⟩
      by_cases one : x.sub = []
      · exact .inl one
      · refine .inr (Classical.byContradiction fun no => value ?_)
        rw [idleReturn facts ready hz h hx one (.inl no), family]
        rfl
    have mark := (targets.2 x used).1
    rw [family] at mark
    exact mark.1

/-- The starter's redirects at a launch reach only copies of its own first
activation and of its enclosing members', never a copy of one of its direct
children's: each child's identity extends the starter's. -/
theorem starterRedirectsApart (facts : MemberFacts c env J V den T m) (openEnd : m.ended = none)
    (launch : b.Occurs c env m) {z : StrandId} {key : MemberKey} (starts : b.Starts z key) :
    ∀ x ∈ b.starter.reach.redirect, ∀ i, x.2.root ≠ (copyPlace (z, 0) i).root := by
  obtain ⟨reach, present, _, _, ⟨fs, frames⟩, _, _, step, rest⟩ := launch
  have state := (preserves facts openEnd).state ⟨reach, .step _ _ _ (.strand b.starter.id) step rest⟩
  have live : b.starter.completed = false := by
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨t', found, active⟩, _⟩ := stepStrand_next_shape raw
    have same : t' = b.starter := Option.some.inj (found.symm.trans present)
    rw [← same]
    exact active
  have roots := (shaped state present live).2
  have under : b.starter.id <+: b.frame.origin := by
    have owner := (state.get present).owner
    have origin : b.starter.origin = b.frame.origin := by simp only [Strand.origin, frames]
    rw [origin] at owner
    exact owner.under
  have new : ¬ z <+: b.starter.id := by
    intro pre
    have l1 := Lineage.lengthLe pre
    have l2 := Lineage.lengthLe under
    rw [starts.2.2.2.2.1, starts.1] at l1
    simp only [List.length_append, List.length_singleton] at l1
    omega
  intro x hx i
  exact notAbove roots new hx i

/-! ## Places between the launch and the join

What the storage comparison after the join (#1164) reads of the actual
execution: a child's run alone from the launch, the writes of its siblings,
and the launch itself away from the child bindings. -/

/-- A child's run alone from the launch keeps every activation outside its
subtree. -/
theorem soloActsAlong (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {z : StrandId} (hz : z ∈ ids)
    {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) :
    ∀ act : ActId, ¬ z <+: act.1 → (act ∈ b.start.store.acts ↔ act ∈ u.store.acts) := by
  have each := soloActs facts ready hz position
  suffices ∀ a d, StepsAlone c env.solo z (fun _ => True) a d →
      StepsAlone c env.solo z (fun _ => True) b.start a →
      ∀ act : ActId, ¬ z <+: act.1 → (act ∈ a.store.acts ↔ act ∈ d.store.acts) from
    this _ _ position.alone (.refl _)
  intro a d path pre
  induction path with
  | refl => exact fun _ _ => Iff.rfl
  | step a d e here first _ ih =>
    intro act out
    exact (each a d pre first act out).trans
      (ih (pre.trans (.step _ _ _ here first (.refl _))) act out)

/-- A child's run alone from the launch keeps the observation of a place no
write of the run covers and whose binding lies outside the child's
subtree. -/
theorem soloObserve (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {z : StrandId} (hz : z ∈ ids)
    {key : MemberKey} {child : Strand P} {u : Machine P}
    (position : MemberPosition c env m z key child b.start u) {x : Place}
    (outside : ∀ act name, x.root = .binding act name → ¬ z <+: act.1)
    (clear : ∀ e ∈ stepEvents b.start u, ∀ a, e.kind = .access a → a.writes = true →
      a.place.covers x = false) :
    b.start.store.observe x = u.store.observe x :=
  PlaceFrame.alone_observe (PlaceFrame.reached (fromStart ready.wait.launch)) position.alone
    (fun a d pre step act name root => soloActs facts ready hz position a d pre step act
      (outside act name root)) clear

/-- A place covering one that another place overlaps overlaps that place. -/
theorem overlapsOfCover {p q x : Place} (hp : p.covers x = true) (over : q.overlaps x = true) :
    p.overlaps q = true := by
  unfold Place.overlaps at over
  rcases Bool.or_eq_true_iff.mp over with h | h
  · exact overlapsOfCommon hp h
  · simp [Place.overlaps, ov_covers_trans hp h]

/-- Once a write of child `z`, covered by its view, covers `x`, no sibling's
write between the launch and the join overlaps `x`; so only the child's
branch, and steps outside the starter, from which `x` is protected, change
it. -/
theorem outsideChild (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {z : StrandId} {key : MemberKey}
    (xz : b.Starts z key) {n₁ : Machine P} (atOne : ∀ x ∈ b.start.members, x ∈ n₁.members)
    {a : Access} (ac : AccessCovered V den n₁ z key a) (aw : a.writes = true)
    {x : Place} (cover : a.place.covers x = true) (ord : OrdinaryRoot x.root)
    (held : ∀ o, x.root = .state o → o ∈ b.starter.reach.holding)
    (notChild : ∀ z' ∈ ids, ∀ act name, x.root = .binding act name → ¬ z' <+: act.1)
    (outY : OutsidePreserves c env b.start m y x) : OutsidePreserves c env b.start m z x := by
  intro u v src path step rest notZ
  have launch := ready.wait.launch
  have reached := Lineage.append (fromStart launch) path
  by_cases inside : y <+: u.originOf src.concerns
  · apply memberPlaceFrame _ _ c env u v src _ reached step
    rintro (⟨e, he, d, kind, dw, over⟩ | ⟨act, name, root, changed⟩)
    · by_cases same : d.place.root = x.root
      · obtain ⟨z', _, key', xz', under, dc, reach⟩ := actualAccess facts ready path step rest
          inside he kind (same ▸ ord) (fun o r => held o (same ▸ r))
        have different : z ≠ z' := fun eq => notZ (eq ▸ under)
        have apart := writesApart facts launch atOne
          (membersKept (fromStart launch) launch.2.2.2.2.2.2.2.2) xz xz' different ac dc aw dw reach
          (OrdinaryRoot.not_frozen (same ▸ ord))
        rw [overlapsOfCover cover over] at apart
        cases apart
      · rw [ov_overlaps_of_root same] at over
        cases over
    · obtain ⟨_, _, _, z', hz', _, branch, _⟩ := branchOfStep facts ready path step rest inside
      have during := (Ordinary.onPath facts (Ordinary.advances facts ready.live)).step u v src
        reached step rest
      exact notChild z' hz' act name root (Lineage.chain branch (during.acts act changed).1)
  · exact outY u v src path step rest inside

/-- With no write below the waiting starter at or above `x` between the launch
and the join, the join's entry shows at `x` what the launch left. -/
theorem keptSinceLaunch (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {x : Place}
    (notChild : ∀ z ∈ ids, ∀ act name, x.root = .binding act name → ¬ z <+: act.1)
    (outY : OutsidePreserves c env b.start m y x)
    (quiet : ∀ u v src, Reaches c env b.start u → stepAt c env u src = some v →
      Reaches c env v m → y <+: u.originOf src.concerns → ∀ e ∈ stepEvents u v, ∀ d,
        e.kind = .access d → d.writes = true → d.place.covers x = false) :
    b.start.store.observe x = m.store.observe x := by
  suffices ∀ u w, Reaches c env u w → Reaches c env b.start u → Reaches c env w m →
      u.store.observe x = w.store.observe x from
    this _ _ ready.wait.launch.2.2.2.2.2.2.2.2 (.refl _) (.refl _)
  intro u w run
  induction run with
  | refl => intros; rfl
  | step a d e src step later ih =>
    intro pre post
    refine Eq.trans ?_ (ih (pre.tail step) post)
    have rest := Lineage.append later post
    by_cases inside : y <+: a.originOf src.concerns
    · have reached := Lineage.append (fromStart ready.wait.launch) pre
      refine (PlaceFrame.step (PlaceFrame.reached reached) step).observes
        (fun ev he acc kind hw => quiet a d src pre step rest inside ev he acc kind hw) ?_
      intro act name root
      apply Classical.byContradiction
      intro changed
      obtain ⟨_, _, _, z, hz, _, branch, _⟩ := branchOfStep facts ready pre step rest inside
      have during := (Ordinary.onPath facts (Ordinary.advances facts ready.live)).step a d src
        reached step rest
      exact notChild z hz act name root (Lineage.chain branch (during.acts act changed).1)
    · exact PlaceFrame.agrees_observe (outY a d src pre step rest inside)

/-- Every membership at the launch is still listed at the join. -/
theorem membersAtJoin (ready : JoinReady c env m y k st b ids n) :
    ∀ x ∈ b.start.members, x ∈ m.members :=
  membersKept (fromStart ready.wait.launch) ready.wait.launch.2.2.2.2.2.2.2.2

/-- A read or a claim of a word by a step below the waiting starter between the launch and
the join is made by a child's subtree, and the word is private to that child: the child's
site is unbarred, and an unbarred member's shared access can only be of a cell private to
it. -/
theorem wordClaim (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n) {u v : Machine P} {src : StepSource}
    (path : Reaches c env b.start u) (step : stepAt c env u src = some v)
    (rest : Reaches c env v m) (inside : y <+: u.originOf src.concerns)
    {e : Event} (he : e ∈ stepEvents u v) {d : Access} (kind : e.kind = .access d)
    (shared : d.shared = true) :
    ∃ z ∈ ids, z <+: u.originOf src.concerns ∧ m.privateWord z d.place.root = true := by
  obtain ⟨t, get, active, z, hz, sub, branch, _⟩ := branchOfStep facts ready path step rest inside
  have launch := ready.wait.launch
  have before := Lineage.append (fromStart launch) path
  have onPath := Ordinary.onPath facts (Ordinary.advances facts ready.live)
  have during := onPath.step u v src before step rest
  obtain ⟨origin, i, record⟩ := during.recorded e he
  have members := membersKept (fromStart launch) launch.2.2.2.2.2.2.2.2
  obtain ⟨_, key, _, born, fresh, _⟩ := ready.wait.children z hz
  have starts := startsAt ready.wait born fresh
  have unbarred : ((V key.origin key.site).member key.index).barred J = false := by
    have h := MemberSite.unbarred launch facts.faithful.sites facts.permitted starts.2.2.2.1
    rw [starts.2.1, starts.1]
    exact h
  have recorded : e ∈ m.trace.toList :=
    List.mem_iff_getElem?.mpr ⟨i, by simpa only [Array.getElem?_toList] using record⟩
  exact ⟨z, hz, branch, facts.faithful.sites.wordPrivate ⟨facts.reached, .refl m⟩ recorded kind
    shared (origin.symm ▸ branch) (members _ born) unbarred⟩

end
end JoinProtection

theorem memberJoinAvailable : MemberJoinAvailable := by
  intro C P Q _ c env J V den T m facts y k st b ids n ready
  exact JoinProtection.inputs facts ready

end Kernel
