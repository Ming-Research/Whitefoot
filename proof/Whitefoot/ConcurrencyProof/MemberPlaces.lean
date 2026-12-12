import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OpProof.WindowFacts
import Whitefoot.RelProofs

/-! # Protection of prospective accesses and pending reduction targets (#1032)

This part proves `MemberPlacesStable` of `ConcurrencyLemmas.lean`.
The other parts of the member simulation use only its statement.
-/

namespace Kernel.MemberPlaceProbe

/-- Preserve occupancy and the number of children, including at an ancestor
whose contents change. -/
def shape (v : Option Held) : Option Nat :=
  v.map fun h => match h with
  | .owned (.agg _ _ ps) => ps.length
  | _ => 0

theorem width {ps ps' : Parts} {i : Nat} {x : Option Owned}
    (put : ps.set? i x = some ps') : ps'.length = ps.length := by
  induction i generalizing ps ps' with
  | zero =>
    cases ps <;> cases x <;> simp [Parts.set?] at put <;> subst ps' <;> rfl
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.set?] at put
    | vacant r =>
      obtain ⟨q, h, rfl⟩ := WinFacts.map_some
        (show (r.set? i x).map Parts.vacant = some ps' from put)
      exact congrArg Nat.succ (ih h)
    | full v r =>
      obtain ⟨q, h, rfl⟩ := WinFacts.map_some
        (show (r.set? i x).map (Parts.full v) = some ps' from put)
      exact congrArg Nat.succ (ih h)

def atShape (v : Owned) (p : Path) := shape ((v.at? p).map Held.owned)

theorem set_part {ps ps' : Parts} {i : Nat} {x : Option Owned} {heap : Bool} {tag : Nat}
    {q : Path} (put : ps.set? i x = some ps')
    (same : ∀ t, q = i :: t →
      ∃ a b, ps.get? i = some (some a) ∧ x = some b ∧ atShape b t = atShape a t) :
    atShape (.agg heap tag ps') q = atShape (.agg heap tag ps) q := by
  cases q with
  | nil => simp [atShape, Owned.at?, shape, width put]
  | cons j t =>
    by_cases h : j = i
    · subst j
      obtain ⟨a, b, ha, rfl, hab⟩ := same t rfl
      simpa only [atShape, Owned.at?, WinFacts.get?_set?_self _ _ _ _ put, ha] using hab
    · simp only [atShape, Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ put h]

theorem set_shape {v v' : Owned} {w : Option Owned} {p q : Path}
    (put : v.setAt p w = some v') (away : ¬ p <+: q) : atShape v' q = atShape v q := by
  induction p generalizing v v' q with
  | nil => exact (away ⟨q, rfl⟩).elim
  | cons i t ih =>
    cases t with
    | nil =>
      cases v <;> simp only [Owned.setAt] at put <;> try contradiction
      obtain ⟨_, hp, rfl⟩ := WinFacts.map_some put
      exact set_part hp (fun t he => (away ⟨t, he.symm⟩).elim)
    | cons j r =>
      cases v <;> simp only [Owned.setAt] at put <;> try contradiction
      split at put <;> try contradiction
      rename_i a ha
      split at put <;> try contradiction
      rename_i b hb
      obtain ⟨_, hp, rfl⟩ := WinFacts.map_some put
      apply set_part hp
      intro t ht
      refine ⟨a, b, ha, rfl, ih hb ?_⟩
      rintro ⟨s, hs⟩
      exact away ⟨s, (congrArg (List.cons i) hs).trans ht.symm⟩

theorem put_shape {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q ≠ true) :
    s'.acts = s.acts ∧ shape (s'.get? q) = shape (s.get? q) := by
  obtain ⟨r, t⟩ := p
  obtain ⟨u, l⟩ := q
  cases t with
  | nil =>
    have ne : u ≠ r := fun h => away (ov_covers_iff.mpr ⟨h, ⟨l, rfl⟩⟩)
    rw [Store.put_root] at put
    cases put
    rw [Store.get?_setRoot_other s w (p := ⟨u, l⟩) ne]
    exact ⟨by cases w <;> rfl, rfl⟩
  | cons i t =>
    suffices h : ∀ v v' x, s.root? r = some (.owned v) → v.setAt (i :: t) x = some v' →
        s' = s.setRoot r (some (.owned v')) →
        s'.acts = s.acts ∧ shape (s'.get? ⟨u, l⟩) = shape (s.get? ⟨u, l⟩) by
      simp only [Store.put] at put
      split at put <;> try contradiction
      all_goals
        obtain ⟨_, hs, he⟩ := WinFacts.map_some put
        exact h _ _ _ (by assumption) hs he.symm
    rintro v v' x hv hs rfl
    refine ⟨rfl, ?_⟩
    by_cases he : u = r
    · subst u
      have h := set_shape (q := l) hs (fun hp => away (ov_covers_iff.mpr ⟨rfl, hp⟩))
      cases l <;> simpa only [Store.get?, Store.root?_setRoot_self, hv, atShape, Owned.at?,
        Option.map_some] using h
    · rw [Store.get?_setRoot_other _ _ (p := ⟨u, l⟩) he]

/-- Even an empty slot stays addressable. -/
theorem put_exists {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q ≠ true) :
    s'.placeExists q = s.placeExists q := by
  have root : s'.rootExists q.root = s.rootExists q.root := by
    cases q.root <;> simp [Store.rootExists, (put_shape put away).1]
  have kept : ∀ l, l <+: q.path →
      shape (s'.get? ⟨q.root, l⟩) = shape (s.get? ⟨q.root, l⟩) := by
    intro l hl
    exact (put_shape (q := ⟨q.root, l⟩) put
      (fun h => away (ov_covers_trans h (ov_covers_iff.mpr ⟨rfl, hl⟩)))).2
  have occ : (fun n => s'.holds ⟨q.root, q.path.take n⟩) =
      (fun n => s.holds ⟨q.root, q.path.take n⟩) := by
    funext n
    have e := congrArg Option.isSome (kept _ ⟨q.path.drop n, List.take_append_drop n q.path⟩)
    simpa [Store.holds, shape] using e
  have pre : q.path.dropLast <+: q.path := by
    rcases rel_nil_or_snoc q.path with h | ⟨l, i, h⟩
    · rw [h]; exact ⟨[], rfl⟩
    · rw [h, (rel_snoc_last l i).2]; exact ⟨[i], rfl⟩
  unfold Store.placeExists
  rw [root, occ]
  cases q.path.getLast? with
  | none => rfl
  | some i =>
    congr 1
    have test := congrArg (fun k : Option Nat => decide (i < k.getD 0)) (kept _ pre)
    refine Eq.trans ?left (test.trans ?right)
    case' left => cases s'.get? ⟨q.root, q.path.dropLast⟩
    case' right => cases s.get? ⟨q.root, q.path.dropLast⟩
    all_goals
      first
      | solve | simp [shape]
      | rename_i h
        cases h with
        | owned v => cases v <;> simp [shape] <;> exact decide_eq_decide.mpr Iff.rfl
        | ref | range => simp [shape]

/-- The lookup alone does not imply existence, even for two parents
with the same first slot and the same result at every other index. -/
example :
    let r := Root.binding ([], 0) "a"
    let s : Store := { acts := [([], 0)] }
    let a := s.setRoot r (some (.owned (.agg false 0 (.vacant (.vacant .nil)))))
    let b := s.setRoot r (some (.owned (.agg false 0 (.vacant .nil))))
    a.get? ⟨r, [1]⟩ = b.get? ⟨r, [1]⟩ ∧
      a.placeExists ⟨r, [1]⟩ = true ∧ b.placeExists ⟨r, [1]⟩ = false :=
  ⟨rfl, rfl, rfl⟩

variable {P Q : Type}

/-- Only the prospective side has to avoid the original cells. The machines
can differ, provided both still list the two direct members of this site. -/
theorem different_runs {s t : Machine P} {a b : Access} {V : Views Q} {den : Denotes Q}
    {o y z : StrandId} {n i j : Nat} {cells : List Cell}
    (left : AccessCovered V den s y ⟨o, n, i, true⟩ a)
    (right : AccessCovered V den t z ⟨o, n, j, true⟩ b)
    (listedR : (z, ⟨o, n, j, true⟩) ∈ s.members)
    (listedL : (y, ⟨o, n, i, true⟩) ∈ t.members)
    (privateRoots : ∀ r, OwnRoot y r → ¬ OwnRoot z r)
    (writing : b.writes = true)
    (sep : Q → Q → Derived) (acc : Nat → Option AccBy)
    (ok : ∀ u ∈ ((V o n).member i).accesses, ∀ v ∈ ((V o n).member j).accesses,
      pairOk sep acc u v = true)
    (sound : ∀ p q x w, den o n i p x → den o n j q w → sep p q = .proved →
      x.overlaps w = false)
    (cell : ∀ d, (acc d).isSome = true → ∀ u ∈ ((V o n).member i).accesses,
      u.use.cell? = some d → ∃ cl ∈ cells, ∃ p, u.place = some p ∧
        ∀ x, den o n i p x → x = cl.cell)
    (redirected : ∀ cl ∈ cells, cl.cell.covers a.place ≠ true) :
    a.place.overlaps b.place = false := by
  by_cases root : a.place.root = b.place.root
  case neg => exact ov_overlaps_of_root root
  rcases left with own | ⟨outside, u, hu, un, _, uc⟩
  · rw [root] at own
    rcases right with other | ⟨excluded, _⟩
    · exact (privateRoots _ own other).elim
    · exact (excluded y _ listedL rfl rfl own).elim
  rcases right with own | ⟨_, v, hv, vn, vw, vc⟩
  · rw [← root] at own
    exact (outside z _ listedR rfl rfl own).elim
  have pair := ok u hu v hv
  by_cases both : accumulatingPair acc u.use v.use = true
  · unfold accumulatingPair at both
    split at both <;> try contradiction
    rename_i d e hd he
    obtain ⟨cl, hc, q, hq, chosen⟩ := cell d (Bool.and_eq_true_iff.mp both).2 u hu hd
    rcases uc with h | ⟨p, x, hp, hx, covers⟩
    · simp [hq] at h
    · have eq := Option.some.inj (hp.symm.trans hq)
      subst p
      rw [chosen x hx] at covers
      exact (redirected cl hc covers).elim
  have nacc : accumulatingPair acc u.use v.use = false := by simpa using both
  have hw := vw writing
  rcases uc with ua | ⟨p, x, ua, hx, covers⟩ <;>
    rcases vc with vb | ⟨q, w, vb, hy, covers'⟩ <;>
    simp [pairOk, un, vn, hw, nacc, ua, vb] at pair
  exact ov_apart_of_covers (sound p q x w hx hy pair) covers covers'

theorem redirected_away {r : List (Place × Place)} {p cl copy : Place}
    (mem : (cl, copy) ∈ r) (orig : cl.outsideCopies = true)
    (copies : ∀ e ∈ r, e.2.outsideCopies = false) :
    cl.covers (p.redirectBy r) ≠ true := by
  intro cover
  unfold Place.redirectBy at cover
  cases h : r.find? (fun (c, _) => c.covers p) with
  | none =>
    rw [h] at cover
    have missing := List.find?_eq_none.mp h (cl, copy) mem
    simp [cover] at missing
  | some e =>
    obtain ⟨c, q⟩ := e
    rw [h] at cover
    have eq : q.root = cl.root := (ov_covers_iff.mp cover).1
    have no : q.outsideCopies = false := copies _ (List.mem_of_find?_eq_some h)
    unfold Place.outsideCopies at no orig
    rw [eq, orig] at no
    contradiction

theorem part_handles {ps : Parts} {i : Nat} {v : Owned} {o : ObjId}
    (get : ps.get? i = some (some v)) (has : o ∈ v.handles) : o ∈ ps.handles := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> simp [Parts.get?] at get
    subst v
    exact List.mem_append_left _ has
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.get?] at get
    | vacant r => exact ih (ps := r) get
    | full w r => exact List.mem_append_right _ (ih (ps := r) get)

theorem path_handles {v h : Owned} {l : Path} {o : ObjId}
    (get : v.at? l = some h) (has : o ∈ h.handles) : o ∈ v.handles := by
  induction l generalizing v with
  | nil => simp [Owned.at?] at get; exact get.symm ▸ has
  | cons i l ih =>
    cases v <;> simp only [Owned.at?] at get <;> try contradiction
    split at get <;> try contradiction
    rename_i a ha
    exact part_handles ha (ih get)

def Live (m : Machine P) (o : ObjId) := ∃ ob, m.obj? o = some ob ∧ ob.live = true

theorem stored_live {m : Machine P} {st : Strand P} {p : Place} {h : Held} {o : ObjId}
    (res : MemberResources m st) (get : m.store.get? p = some h) (has : o ∈ h.handleList) :
    Live m o := by
  cases h with
  | ref | range => simp [Held.handleList] at has
  | owned v =>
    obtain ⟨w, root, atPath⟩ := rel_get?_owned get
    obtain ⟨entry, found, val⟩ := WinFacts.map_some root
    apply res.1 entry (List.mem_of_find?_eq_some found) o
    rw [val]
    exact path_handles atPath has

/-- The earlier binding or held-state read is the base case. At a frozen
link the induction hypothesis supplies actual liveness before agreement
on that link is needed. -/
theorem selected_live {m n : Machine P} {st t : Strand P} {f : Frame P}
    {source : Place → Prop} {o : ObjId}
    (res : MemberResources m st)
    (base : ∀ p, source p → LocalTo [n.store] f.act t.reach.redirect p →
      ((∃ a name, p.root = .binding a name) ∨ ∃ u, p.root = .state u ∧ u ∈ t.reach.holding) →
      PlaceAgrees m.store n.store p)
    (frozen : ∀ u p, source p → p.root = .frozen u → Live m u →
      PlaceAgrees m.store n.store p)
    (sel : SelectsHandle n.store t f source o) : Live m o := by
  induction sel with
  | @selected p h obj src loc get has root =>
    have e := (base p src loc root).2 p (ov_covers_refl p)
    exact stored_live res (e.trans get) has
  | @frozen u p h obj _ src root get has ih =>
    have e := (frozen u p src root ih).2 p (ov_covers_refl p)
    exact stored_live res (e.trans get) has

end Kernel.MemberPlaceProbe
