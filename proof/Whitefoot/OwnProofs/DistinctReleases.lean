import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.Resolution
import Std.Data.String.ToNat

/-!
# Part L4, block G, part 5. Distinct places on an edge [STOR-3]

Each move out of a field releases siblings at different depths and
the owner itself. The owner then stays dead through the exit. The
other releases name live owners or event-specific temporaries.
Compare the places selected in the store after the row, before any
pending release. Selection here needs no assumption of occupancy. No
place in the list is the place of an earlier release or lies under it
(`releasesOrdered`), so no release takes the value of a later one.
-/

namespace Kernel
namespace ExitPlaces

variable {Ty : Type}

structure ReleaseSite (Ty : Type) where
  tc : TypeCells Ty
  val : Valuation
  store : Store
  act : ActId

abbrev Release (Ty : Type) := Loc Ty × Ty

def ReleaseSite.picks (d : ReleaseSite Ty) (r : Release Ty) (q : Place) :=
  concretizesB d.tc d.val d.store d.act r.1 q = true

/-- A list none of whose selections is an earlier one or lies under it, and a
bound on where they lie. -/
structure Separate (d : ReleaseSite Ty) (rs : List (Release Ty)) (P : Place → Prop) : Prop where
  apart : rs.Pairwise fun r s => ∀ q q', d.picks r q → d.picks s q' → q.covers q' = false
  bound : ∀ r ∈ rs, ∀ q, d.picks r q → P q

variable {d : ReleaseSite Ty} {rs ss : List (Release Ty)} {P Q U : Place → Prop}

theorem covers_root {q q' : Place} (h : q.covers q' = true) : q'.root = q.root :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem covers_path {q q' : Place} (h : q.covers q' = true) : q.path <+: q'.path :=
  List.isPrefixOf_iff_prefix.mp (Bool.and_eq_true_iff.mp h).2

theorem covers_self (q : Place) : q.covers q = true := by
  simp [Place.covers, List.isPrefixOf_iff_prefix]

theorem Separate.nil : Separate d [] P := ⟨.nil, by simp⟩

theorem Separate.one {r : Release Ty} (h : ∀ q, d.picks r q → P q) :
    Separate d [r] P :=
  ⟨by simp, fun _ hr => List.mem_singleton.mp hr ▸ h⟩

theorem Separate.weaken (h : Separate d rs P) (f : ∀ q, P q → Q q) : Separate d rs Q :=
  ⟨h.apart, fun r hr q hq => f q (h.bound r hr q hq)⟩

theorem Separate.append (h : Separate d rs P) (g : Separate d ss Q)
    (disj : ∀ q q', P q → Q q' → q.covers q' = false) (left : ∀ q, P q → U q) (right : ∀ q, Q q → U q) :
    Separate d (rs ++ ss) U := by
  refine ⟨List.pairwise_append.mpr ⟨h.apart, g.apart, ?_⟩, ?_⟩
  · exact fun r hr s hs q q' hq hq' => disj q q' (h.bound r hr q hq) (g.bound s hs q' hq')
  · intro r hr q hq
    rcases List.mem_append.mp hr with hm | hm
    · exact left q (h.bound r hm q hq)
    · exact right q (g.bound r hm q hq)

/-- Selections with separate roots are separate. -/
theorem Separate.roots (h : Separate d rs P) (g : Separate d ss Q)
    (same : ∀ q q', q'.root = q.root → P q → P q') (disj : ∀ q, P q → Q q → False)
    (left : ∀ q, P q → U q) (right : ∀ q, Q q → U q) : Separate d (rs ++ ss) U :=
  h.append g (fun q q' hq hq' => Bool.eq_false_iff.mpr fun c => disj q' (same q q' (covers_root c) hq) hq') left right

/-- Put the recursive releases at the moved field's position. Only the
order of the recursive releases relative to the later siblings changes. -/
theorem Separate.insertAt (h : Separate d (rs ++ ss) P) (i : Nat)
    (back : ∀ s ∈ ss, ∀ r ∈ rs, ∀ q q', d.picks s q → d.picks r q' → q.covers q' = false) :
    Separate d (rs.take i ++ ss ++ rs.drop i) P := by
  obtain ⟨siblings, inner, apart⟩ := List.pairwise_append.mp h.apart
  rw [← List.take_append_drop i rs] at siblings
  obtain ⟨before, after, across⟩ := List.pairwise_append.mp siblings
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨before, inner, ?_⟩, after, ?_⟩, ?_⟩
  · exact fun r hr => apart r (List.mem_of_mem_take hr)
  · intro r hr s hs
    rcases List.mem_append.mp hr with hl | hi
    · exact across r hl s hs
    · exact back r hi s (List.mem_of_mem_drop hs)
  · intro r hr
    refine h.bound r ?_
    rcases List.mem_append.mp hr with hl | ht
    · exact List.mem_append.mpr ((List.mem_append.mp hl).imp_left List.mem_of_mem_take)
    · exact List.mem_append.mpr (.inl (List.mem_of_mem_drop ht))

/-- Each selected place determines the index that produced it, even
when some indices produce no release. -/
theorem indexed {α : Type} {xs : List α} {f : α → Option (Release Ty)}
    (hn : xs.Nodup) (atIndex : α → Place → Prop)
    (hits : ∀ i ∈ xs, ∀ r, f i = some r → ∀ q, d.picks r q → P q ∧ atIndex i q)
    (inj : ∀ i j q q', atIndex i q → atIndex j q' → q.covers q' = true → i = j) :
    Separate d (xs.filterMap f) P := by
  constructor
  · induction xs with
    | nil => exact .nil
    | cons i xs ih =>
      obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
      have tail := ih hn (fun j hj => hits j (List.mem_cons_of_mem _ hj))
      rw [List.filterMap_cons]
      cases he : f i with
      | none => exact tail
      | some r =>
        refine List.pairwise_cons.mpr ⟨?_, tail⟩
        intro s hs q q' hq hq'
        obtain ⟨j, hj, hj'⟩ := List.mem_filterMap.mp hs
        refine Bool.eq_false_iff.mpr fun over => ?_
        have eq := inj i j q q' (hits i (by simp) r he q hq).2
          (hits j (List.mem_cons_of_mem _ hj) s hj' q' hq').2 over
        exact hi (eq ▸ hj)
  · intro r hr q hq
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hr
    exact (hits i hi r he q hq).1

theorem binding {x : String} {t : Ty} {q : Place}
    (h : d.picks (bindingLoc x, t) q) : q = Place.binding d.act x := by
  simpa [ReleaseSite.picks, bindingLoc, concretizesB, concretize, rootSel, Sel.places] using h

/-! ## The siblings of one moved field -/

def AtPath (d : ReleaseSite Ty) (x : String) (pre : List (StepR Ty)) (p : Place) :=
  concretize d.tc d.val d.store d.act ⟨.binding x, pre⟩ = some (.one p)

theorem AtPath.next {x : String} {pre : List (StepR Ty)} {p : Place} (h : AtPath d x pre p)
    {s : StepR Ty} {i : Nat} (hs : selStep d.tc d.val d.store (.one p) s = some (.one (p.below [i]))) :
    AtPath d x (pre ++ [s]) (p.below [i]) := by
  unfold AtPath concretize at h ⊢
  simp only [List.foldl_append, h, List.foldl_cons, Option.bind_some, hs, List.foldl_nil]

/-- A part of `p` other than its `i`-th. -/
def Sibling (p : Place) (i : Nat) (q : Place) := ∃ j, j ≠ i ∧ q = p.below [j]

/-- A place strictly under `p`. -/
def Deeper (p q : Place) := q.root = p.root ∧ p.path <+: q.path ∧ p.path.length < q.path.length

theorem Sibling.deeper {p q : Place} {i : Nat} (h : Sibling p i q) : Deeper p q := by
  obtain ⟨j, _, rfl⟩ := h
  exact ⟨rfl, List.prefix_append _ _, by simp [Place.below]⟩

theorem children {x : String} {pre : List (StepR Ty)} {p : Place} (hp : AtPath d x pre p)
    (fs : List Ty) (i : Nat) (step : Nat → StepR Ty)
    (hs : ∀ j, selStep d.tc d.val d.store (.one p) (step j) = some (.one (p.below [j]))) :
    Separate d ((List.range fs.length).filterMap fun k =>
      if k == i then none else (fs[k]?).map fun t =>
        (Loc.path ⟨.binding x, pre ++ [step k]⟩, t)) (Sibling p i) := by
  apply indexed List.nodup_range (fun j q => q = p.below [j])
  · intro j _ r hr q hq
    split at hr
    · contradiction
    rename_i other
    obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp hr
    have h := hp.next (hs j)
    unfold AtPath at h
    have eq : q = p.below [j] := by
      simpa [ReleaseSite.picks, concretizesB, h, Sel.places] using hq
    exact ⟨⟨j, by simpa using other, eq⟩, eq⟩
  · intro j k q q' hj hk over
    have within := covers_path over
    rw [hj, hk] at within
    have same := within.eq_of_length (by simp [Place.below])
    simpa [Place.below] using same

theorem levels {p : Place} {i : Nat} (h : Separate d rs (Sibling p i))
    (g : Separate d ss (Deeper (p.below [i]))) : Separate d (rs ++ ss) (Deeper p) := by
  apply h.append g
  · rintro q q' ⟨j, ne, rfl⟩ hl
    refine Bool.eq_false_iff.mpr fun over => ne ?_
    have same := (List.prefix_of_prefix_length_le (covers_path over) hl.2.1 (by simp [Place.below])).eq_of_length
      (by simp [Place.below])
    simpa [Place.below] using same
  · exact fun _ hq => hq.deeper
  · intro q hq
    exact ⟨hq.1, (List.prefix_append _ _).trans hq.2.1, Nat.lt_trans (by simp [Place.below]) hq.2.2⟩

/-- No place strictly under the moved part covers one of its siblings. -/
theorem levels_back {p : Place} {i : Nat} (h : Separate d rs (Sibling p i))
    (g : Separate d ss (Deeper (p.below [i]))) :
    ∀ s ∈ ss, ∀ r ∈ rs, ∀ q q', d.picks s q → d.picks r q' → q.covers q' = false := by
  intro s hs r hr q q' hq hq'
  refine Bool.eq_false_iff.mpr fun over => ?_
  have long := (g.bound s hs q hq).2.2
  obtain ⟨j, _, rfl⟩ := h.bound r hr q' hq'
  have short := (covers_path over).length_le
  simp [Place.below] at long short
  omega

/-- At one depth the indices distinguish the releases. Every recursive
release is strictly deeper, even if two fields have the same type. -/
theorem descendants (c : Ctx Ty) (x : String) (t : Ty) (pre steps : List (StepR Ty))
    (p : Place) (hp : AtPath d x pre p)
    (hn : StepR.deref ∉ steps) (hs : steps.any StepR.isSlot = false) :
    Separate d (siblingReleases.go c x t pre steps) (Deeper p) := by
  induction steps generalizing t pre p with
  | nil => exact Separate.nil
  | cons s steps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hs
    have tail := fun (w : Ty) (i : Nat)
        (h : selStep d.tc d.val d.store (.one p) s = some (.one (p.below [i]))) =>
      ih w _ _ (hp.next h) (fun h => hn (List.mem_cons_of_mem _ h)) hs.2
    have next : ∀ rs i, Separate d rs (Sibling p i) → Separate d rs (Deeper p) :=
      fun rs i h => h.weaken fun q hq => hq.deeper
    cases s with
    | deref => exact absurd List.mem_cons_self hn
    | field i =>
      have h := children hp (c.tc.fields t) i StepR.field (fun _ => rfl)
      cases hw : stepTy c.tc t (.field i) <;> simp only [siblingReleases.go, hw]
      · exact next _ _ h
      · exact (levels h (tail _ i rfl)).insertAt i (levels_back h (tail _ i rfl))
    | payload v i =>
      have h := children hp (((c.tc.variants t)[v]?).getD []) i (StepR.payload v) (fun _ => rfl)
      cases hw : stepTy c.tc t (.payload v i) <;> simp only [siblingReleases.go, hw]
      · exact next _ _ h
      · exact (levels h (tail _ i rfl)).insertAt i (levels_back h (tail _ i rfl))
    | measure i =>
      cases hw : stepTy c.tc t (.measure i) <;>
        simp only [siblingReleases.go, hw, List.take_zero, List.drop_zero, List.append_nil]
      · exact Separate.nil
      · exact levels (Separate.nil (P := Sibling p i)) (tail _ i rfl)
    | _ => simp [StepR.isSlot] at hs


/-! ## Moves in operand order -/

def SourceNames (b : Body Ty) : Prop :=
  ∀ x, (b.decl? x).isSome = true → machineName x = false

theorem sourceNames {prog : OwnProgram Ty} {b : Body Ty} (h : namesFormed prog = true)
    (hb : b ∈ prog) : SourceNames b := by
  intro x hx
  unfold Body.decl? at hx
  cases he : (b.params ++ b.locals).find? (·.1 == x) with
  | none => simp [he] at hx
  | some p =>
    have hm : x ∈ (b.params ++ b.locals).map Prod.fst :=
      List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩
    have hall := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h b hb)).2
    simpa using List.all_eq_true.mp hall x (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hm))))

def From (d : ReleaseSite Ty) (q : Place) (x : String) :=
  q.root = .binding d.act x ∧ machineName x = false

theorem From.move {q q' : Place} {x : String} (r : q'.root = q.root) (h : From d q x) : From d q' x :=
  ⟨r.trans h.1, h.2⟩

theorem From.unique {q : Place} {x y : String} (hx : From d q x) (hy : From d q y) : x = y :=
  (Root.binding.inj (hx.1.symm.trans hy.1)).2

/-- A projected move cannot be followed by a whole write to that owner
in this row. Whole moves have no sibling or shell release. -/
def protectedMove (ws : List String) : Leaf Ty → Bool
  | .use ⟨.binding x, _ :: _⟩ .move => !ws.contains x
  | _ => true

structure Uses (d : ReleaseSite Ty) (ws : List String) (a b : AState Ty) (rs : List (Release Ty)) : Prop where
  sub : ∀ x ∈ b.live, x ∈ a.live
  parts : Separate d rs fun q => ∃ x, From d q x ∧ x ∈ a.live ∧ x ∉ b.live ∧ x ∉ ws

variable {ws : List String} {a b z : AState Ty} {c : Ctx Ty}

theorem Uses.same : Uses d ws a a [] := ⟨fun _ h => h, .nil⟩

theorem Uses.append (h : Uses d ws a b rs) (g : Uses d ws b z ss) :
    Uses d ws a z (rs ++ ss) := by
  refine ⟨fun x hx => h.sub x (g.sub x hx), h.parts.roots g.parts
    (fun _ _ r ⟨x, hx, rest⟩ => ⟨x, hx.move r, rest⟩) ?_ ?_ ?_⟩
  · rintro q ⟨x, hx, _, hn, _⟩ ⟨y, hy, hm, _⟩
    exact hn (hx.unique hy ▸ hm)
  · rintro q ⟨x, hx, hm, hn, hw⟩
    exact ⟨x, hx, hm, fun h => hn (g.sub x h), hw⟩
  · rintro q ⟨x, hx, hm, rest⟩
    exact ⟨x, hx, h.sub x hm, rest⟩

abbrev Good (a : AState Ty) := Joins.Good (fun _ => True) a

variable [DecidableEq Ty]

theorem moved (ha : Good a) (names : SourceNames c.body) (p : RPlace Ty)
    (hw : protectedMove ws (.use p .move) = true)
    (hok : accessRejection c a p = none) (hc : consumeRejection c p = none) :
    Uses d ws a (consumeEffect c a p) (siblingReleases c p) := by
  cases hr : ownRoot c p with
  | none =>
    simp only [consumeEffect, siblingReleases, hr]
    refine ⟨?_, .nil⟩
    apply Joins.fold_inv (fun s : AState Ty => ∀ x ∈ s.live, x ∈ a.live) (fun _ h => h)
    exact fun _ h _ _ => h
  | some x =>
    have hs : p.steps.any StepR.isSlot = false := by
      cases h : p.steps.any StepR.isSlot
      · rfl
      · simp [consumeRejection, hr, h] at hc
    obtain ⟨root, steps⟩ := p
    cases root with
    | refParam | constant | state => simp [ownRoot] at hr
    | binding y =>
      change (if c.body.isOwn y && !steps.contains .deref then some y else none) = some x at hr
      split at hr <;> try contradiction
      rename_i h
      have hyx := Option.some.inj hr
      subst x
      obtain ⟨ho, hd⟩ := Bool.and_eq_true_iff.mp h
      have hn : StepR.deref ∉ steps := by simpa using hd
      have hroot : ownRoot c ⟨.binding y, steps⟩ = some y := by simp [ownRoot, ho, hn]
      have holder : holderOf c ⟨.binding y, steps⟩ = none := by
        cases steps with
        | nil => rfl
        | cons s ss => cases s <;> first | rfl | exact absurd List.mem_cons_self hn
      have hl : y ∈ a.live := by
        by_cases hy : y ∈ a.live
        · exact hy
        replace hok := access_placed hok
        unfold placeRejection at hok
        split at hok <;> simp [holder, deadUseRejection, hroot, hy] at hok
      simp only [consumeEffect, siblingReleases, hroot]
      refine ⟨fun _ hm => List.mem_of_mem_erase hm, ?_⟩
      split
      · exact .nil
      rename_i he
      have fresh : y ∉ ws := by
        cases steps with
        | nil => exact absurd rfl he
        | cons => simpa [protectedMove] using hw
      cases decl : c.body.decl? y with
      | none => exact .nil
      | some pair =>
        obtain ⟨t, md⟩ := pair
        have dead : y ∉ a.live.erase y := ha.liveNodup.not_mem_erase
        let root := Place.binding d.act y
        have sub := descendants c y t [] steps root rfl hn hs
        have shell : Separate d [(bindingLoc y, t)] (fun q => q = root) :=
          Separate.one fun _ hq => binding hq
        have ordinary := names y (by simp [decl])
        exact sub.append shell
          (fun q q' hq eq => Bool.eq_false_iff.mpr fun over => by
            have long := hq.2.2
            have short := (covers_path over).length_le
            rw [eq] at short
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le long short))
          (fun _ hq => ⟨y, ⟨hq.1, ordinary⟩, hl, dead, fresh⟩)
          (fun _ eq => ⟨y, ⟨congrArg Place.root eq, ordinary⟩, hl, dead, fresh⟩)

theorem leaf (ha : Good a) (names : SourceNames c.body) (l : Leaf Ty)
    (hw : protectedMove ws l = true) (ok : (useLeaf c a l).2 = []) :
    Uses d ws a (useLeaf c a l).1 (leafSiblings c l) := by
  cases l with
  | lit => exact .same
  | use p sp =>
    cases h : accessRejection c a p with
    | some r => simp [useLeaf, h] at ok
    | none =>
      cases sp with
      | bare => simp only [useLeaf, h, leafSiblings]; exact .same
      | move =>
        cases hc : consumeRejection c p with
        | some r => simp [useLeaf, h, hc] at ok
        | none =>
          cases hn : countedRejection c c.counted ((resolve a p).map Loc.root) with
          | some r => simp [useLeaf, h, hc, hn] at ok
          | none =>
            simp only [useLeaf, h, hc, hn, leafSiblings]
            exact moved ha names p hw h hc


omit [DecidableEq Ty] in
/-- Fold owned and reference arguments in their written order. The
accumulator can only append rejections, so a clean suffix requires
every preceding operand to have been accepted. -/
theorem foldUses {α : Type} (xs : List α) (parts : α → List (Release Ty))
    (step : AState Ty × List OwnRejection → α → AState Ty × List OwnRejection)
    (each : ∀ x ∈ xs, ∀ s errors, Good s →
      Good (step (s, errors) x).1 ∧
      ((step (s, errors) x).2 = [] → errors = [] ∧ Uses d ws s (step (s, errors) x).1 (parts x)))
    (ha : Good a) (errors : List OwnRejection) (ok : (xs.foldl step (a, errors)).2 = []) :
    errors = [] ∧ Uses d ws a (xs.foldl step (a, errors)).1 (xs.flatMap parts) := by
  induction xs generalizing a errors with
  | nil => exact ⟨ok, .same⟩
  | cons x xs ih =>
    obtain ⟨hg, hx⟩ := each x List.mem_cons_self _ errors ha
    simp only [List.foldl_cons, List.flatMap_cons] at ok ⊢
    obtain ⟨he, ht⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy)) hg _ ok
    exact ⟨(hx he).1, (hx he).2.append ht⟩

theorem leaves (names : SourceNames c.body) (ha : Good a) (ls : List (Leaf Ty))
    (hw : ls.all (protectedMove ws) = true) (ok : (useLeaves c a ls).2 = []) :
    Uses d ws a (useLeaves c a ls).1 (ls.flatMap (leafSiblings c)) := by
  unfold useLeaves at ok ⊢
  refine (foldUses ls (leafSiblings c) _ ?_ ha [] ok).2
  intro l hl s es hg
  refine ⟨hg.leaf c l, fun he => ?_⟩
  obtain ⟨he, hl'⟩ := List.append_eq_nil_iff.mp he
  exact ⟨he, leaf hg names l (List.all_eq_true.mp hw l hl) hl'⟩

theorem writes_live (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    (writeEffect c a p).live = a.live := by
  unfold writeEffect
  split
  · rfl
  · exact Joins.fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)

theorem window_live (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (w : Ty)
    (k : Loc Ty → Loc Ty → Bool) : (endWindowRefs c a p w k).live = a.live := by
  unfold endWindowRefs
  exact Joins.fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)

omit [DecidableEq Ty] in
theorem bound_live {x y : String} (h : x ∈ (a.bind y).live) : x ∈ a.live ∨ x = y := by
  by_cases hy : y ∈ a.live
  · exact .inl (by simpa [AState.bind, hy] using h)
  · simpa [AState.bind, hy] using h

/-- The only new live names are those the event writes whole. -/
def Adds (a b : AState Ty) (xs : List String) := ∀ x ∈ b.live, x ∈ a.live ∨ x ∈ xs

theorem binders {bs : List (String × Nat)} (c : Ctx Ty) (a : AState Ty) :
    Adds a (bs.foldl (fun s (x, _) => (writeEffect c s (wholeOf x)).bind x) a) (bs.map Prod.fst) := by
  unfold Adds
  apply Joins.fold_inv (fun s : AState Ty => ∀ x ∈ s.live, x ∈ a.live ∨ x ∈ bs.map Prod.fst)
    (fun _ h => .inl h)
  rintro s ih ⟨y, i⟩ hy x hx
  rcases bound_live hx with h | rfl
  · rw [writes_live] at h
    exact ih x h
  · exact .inr (List.mem_map.mpr ⟨_, hy, rfl⟩)

def argParts (c : Ctx Ty) : Arg Ty → List (Release Ty)
  | .own l => leafSiblings c l
  | .ref _ => []

theorem call (names : SourceNames c.body) (ha : Good a)
    (args : List (Arg Ty)) (writes : List (RPlace Ty)) (dest : List String)
    (hw : (ownOperands args).all (protectedMove ws) = true)
    (ok : (callStep c a args writes dest).2 = []) :
    ∃ s, Uses d ws a s (args.flatMap (argParts c)) ∧
      Adds s (callStep c a args writes dest).1 dest := by
  let f := fun (acc : AState Ty × List OwnRejection) (arg : Arg Ty) =>
    match arg with
    | .own l => ((useLeaf c acc.1 l).1, acc.2 ++ (useLeaf c acc.1 l).2)
    | .ref p => (acc.1, acc.2 ++ (formationRejection c acc.1 p).toList)
  let s := (args.foldl f (a, [])).1
  have clean : (args.foldl f (a, [])).2 = [] := by
    exact (List.append_eq_nil_iff.mp ok).1
  refine ⟨s, (foldUses args (argParts c) f ?_ ha [] clean).2, ?_⟩
  · intro arg harg st es hg
    cases arg with
    | ref p =>
      exact ⟨hg, fun he => ⟨(List.append_eq_nil_iff.mp he).1, .same⟩⟩
    | own l =>
      have hm : l ∈ ownOperands args := List.mem_filterMap.mpr ⟨_, harg, rfl⟩
      refine ⟨hg.leaf c l, fun he => ?_⟩
      obtain ⟨he, hl⟩ := List.append_eq_nil_iff.mp he
      exact ⟨he, leaf hg names l (List.all_eq_true.mp hw l hm) hl⟩
  · let w := writes.foldl (writeEffect c) s
    have hwrites : w.live = s.live :=
      Joins.fold_inv (fun u : AState Ty => u.live = s.live) rfl
        (fun u h p _ => (writes_live c u p).trans h)
    let out := (windowChanges c writes).foldl (fun u (x, ty, k) =>
      endWindowRefs c u x ty fun xl t =>
        callKeeps c u k xl t) w
    have hout : out.live = s.live := by
      unfold out
      apply Joins.fold_inv (fun u : AState Ty => u.live = s.live) hwrites
      rintro u h ⟨x, t, k⟩ _
      exact (window_live c u x t _).trans h
    intro x hx
    change x ∈ (dest.foldl (fun s y => (writeEffect c s (wholeOf y)).bind y) out).live at hx
    revert x
    apply Joins.fold_inv (fun u : AState Ty => ∀ x ∈ u.live, x ∈ s.live ∨ x ∈ dest)
      (fun x hm => .inl (hout ▸ hm))
    intro u hu y hy x hx
    rcases bound_live hx with hm | rfl
    · rw [writes_live] at hm
      exact hu x hm
    · exact .inr hy


/-! ## Temporaries and whole owners -/

end ExitPlaces
namespace ExitPlaces

variable {Ty : Type} {d : ReleaseSite Ty} {k : Nat}

def TempName (k : Nat) (x : String) := x = tempName "old" k ∨ ∃ i, x = coverName k i

def Temp (d : ReleaseSite Ty) (k : Nat) (q : Place) := ∃ x, q.root = .binding d.act x ∧ TempName k x

theorem TempName.reserved {x : String} (h : TempName k x) : machineName x = true := by
  have dollar (s : String) : machineName ("$" ++ s) = true := by
    have h : ("$" ++ s).startsWith "$" = true := by
      rw [String.startsWith_string_iff, String.toList_append]
      exact ⟨_, rfl⟩
    simp [machineName, h]
  rcases h with rfl | ⟨i, rfl⟩
  · change machineName ("$" ++ "old" ++ toString k) = true
    rw [String.append_assoc]
    exact dollar _
  · change machineName ("$" ++ ("cov" ++ toString k ++ "_") ++ toString i) = true
    rw [String.append_assoc]
    exact dollar _

theorem Temp.not_source {q : Place} {x : String} (ht : Temp d k q) (h : From d q x) : False := by
  obtain ⟨y, he, hy⟩ := ht
  have hxy := (Root.binding.inj (h.1.symm.trans he)).2
  exact Bool.false_ne_true (h.2.symm.trans (hxy ▸ hy.reserved))

theorem old_ne_cover (k j i : Nat) : tempName "old" k ≠ coverName j i := by
  intro h
  have e := congrArg (fun x : String => x.toList[1]?) h
  change ("$" ++ "old" ++ toString k).toList[1]? =
    ("$" ++ ("cov" ++ toString j ++ "_") ++ toString i).toList[1]? at e
  simp [String.toList_append, show "$".toList = ['$'] by decide,
    show "cov".toList = ['c', 'o', 'v'] by decide] at e

/-- The underscore ends the event number regardless of its digit count. -/
theorem cover_event {j i r : Nat} (he : coverName k i = coverName j r) : k = j := by
  have digits (n : Nat) : '_' ∉ n.repr.toList := by
    rw [Nat.toList_repr]
    intro h
    have hd : '_'.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
    exact absurd hd (by decide)
  have before (u v : List Char) (hu : '_' ∉ u) :
      (u ++ '_' :: v).takeWhile (· != '_') = u := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      simp only [List.mem_cons, not_or] at hu
      simp [Ne.symm hu.1, ih hu.2]
  change "$" ++ ("cov" ++ k.repr ++ "_") ++ i.repr =
    "$" ++ ("cov" ++ j.repr ++ "_") ++ r.repr at he
  simp only [String.append_assoc, String.append_right_inj] at he
  have e := congrArg String.toList he
  simp only [String.toList_append, show "_".toList = ['_'] by decide, List.singleton_append] at e
  have h := congrArg (List.takeWhile (fun c => c != '_')) e
  rw [before _ _ (digits k), before _ _ (digits j)] at h
  exact Nat.repr_inj.mp (String.toList_injective h)

theorem Temp.unique {q : Place} {j : Nat} (h : Temp d k q) (g : Temp d j q) : k = j := by
  obtain ⟨x, hx, ex⟩ := h
  obtain ⟨y, hy, ey⟩ := g
  have he := (Root.binding.inj (hx.symm.trans hy)).2
  rcases ex with rfl | ⟨i, rfl⟩ <;> rcases ey with rfl | ⟨r, rfl⟩
  · exact Nat.repr_inj.mp ((String.append_right_inj ("$" ++ "old")).mp he)
  · exact absurd he (old_ne_cover k j r)
  · exact absurd he.symm (old_ne_cover j k i)
  · exact cover_event he

theorem covered (l : Leaf Ty) (cov : List Nat) (fs : List Ty)
    (h : (!l.consumes || decide cov.Nodup) = true) :
    Separate d (if l.consumes then cov.filterMap fun i =>
        (fs[i]?).map fun t => (bindingLoc (coverName k i), t)
      else []) (Temp d k) := by
  split
  · rename_i hc
    have hn : cov.Nodup := by simpa [hc] using h
    apply indexed hn (fun i q => q = Place.binding d.act (coverName k i))
    · intro i _ r hr q hq
      obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      have eq := binding hq
      exact ⟨⟨_, congrArg Place.root eq, .inr ⟨i, rfl⟩⟩, eq⟩
    · intro i j q q' ei ej over
      have he := (Root.binding.inj ((congrArg Place.root ei).symm.trans ((covers_root over).symm.trans
        (congrArg Place.root ej)))).2
      exact Nat.repr_inj.mp ((String.append_right_inj ("$" ++ ("cov" ++ toString k ++ "_"))).mp he)
  · exact .nil


/-! ## One event -/

variable {a b s : AState Ty} {now later : List String} {rs ts : List (Release Ty)}

def Here (d : ReleaseSite Ty) (k : Nat) (a b : AState Ty) (later : List String) (q : Place) :=
  (∃ x, From d q x ∧ x ∈ a.live ∧ x ∉ b.live ∧ x ∉ later) ∨ Temp d k q

structure EventParts (d : ReleaseSite Ty) (k : Nat) (a b : AState Ty) (now later : List String)
    (rs : List (Release Ty)) : Prop where
  adds : Adds a b now
  parts : Separate d rs (Here d k a b later)

/-- A whole write after the operands can revive a dead binding, but
the construction premise prevents it from reviving one of these owners. -/
theorem Uses.finish (h : Uses d (now ++ later) a s rs) (adds : Adds s b now)
    (temps : Separate d ts (Temp d k)) : EventParts d k a b now later (rs ++ ts) := by
  constructor
  · intro x hx
    exact (adds x hx).imp_left (h.sub x)
  apply h.parts.roots temps (fun _ _ r ⟨x, hx, rest⟩ => ⟨x, hx.move r, rest⟩)
  · rintro q ⟨x, hx, _⟩ ht
    exact ht.not_source hx
  · rintro q ⟨x, hx, hm, hd, hw⟩
    refine .inl ⟨x, hx, hm, ?_, fun hl => hw (List.mem_append.mpr (.inr hl))⟩
    intro hb
    exact (adds x hb).elim hd (fun hn => hw (List.mem_append.mpr (.inl hn)))
  · exact fun _ ht => .inr ht

theorem Uses.only (h : Uses d (now ++ later) a s rs) (adds : Adds s b now) :
    EventParts d k a b now later rs := by
  simpa only [List.append_nil] using h.finish adds (Separate.nil (d := d) (P := Temp d k))

theorem Adds.same (a : AState Ty) (xs : List String) : Adds a a xs := fun _ h => .inl h

theorem Adds.of_live (h : b.live = a.live) : Adds a b now :=
  fun _ hm => .inl (h ▸ hm)

theorem EventParts.empty (h : Adds a b now) : EventParts d k a b now later [] :=
  ⟨h, .nil⟩

variable [DecidableEq Ty] {c : Ctx Ty}

theorem Adds.bind (c : Ctx Ty) (a : AState Ty) (x : String) :
    Adds a ((writeEffect c a (wholeOf x)).bind x) [x] := by
  intro y hy
  simpa only [writes_live, List.mem_singleton] using bound_live hy

theorem reinit_whole {p : RPlace Ty} {x : String} (h : targetJudgment c a p = .reinit x) :
    p.wholeBinding = some x := by
  obtain ⟨r, steps⟩ := p
  cases r <;> cases steps <;> simp [targetJudgment, ownRoot, RPlace.wholeBinding] at h ⊢
  all_goals repeat' first | contradiction | split at h
  all_goals grind

theorem assignment (p : RPlace Ty) (src : Src Ty)
    (h : Uses d (p.wholeBinding.toList ++ later) a (useLeaves c a src.leaves).1
      (src.leaves.flatMap (leafSiblings c))) :
    EventParts d k a (evStep c a (.assign p src)).1 p.wholeBinding.toList later
      (evTempReleases c a k (.assign p src)) := by
  let st := (useLeaves c a src.leaves).1
  have adds : Adds st (evStep c a (.assign p src)).1 p.wholeBinding.toList := by
    simp only [evStep]
    split
    · exact Adds.same _ _
    split
    · exact Adds.same _ _
    · rename_i x ht
      intro y hy
      rw [reinit_whole ht]
      simp only [writes_live] at hy
      simpa only [Option.toList_some, List.mem_singleton] using bound_live hy
    · exact Adds.of_live (writes_live c st p)
  simp only [evTempReleases]
  split
  · exact h.finish adds (Separate.one fun q hq =>
      ⟨_, congrArg Place.root (binding hq), .inl rfl⟩)
  · exact h.only adds

theorem event (ha : Good a) (names : SourceNames c.body) (e : Ev Ty)
    (ok : (evStep c a e).2 = [])
    (hw : e.operands.all (protectedMove (e.valueWrites ++ later)) = true)
    (hc : (match e with
      | .select l _ _ is | .destructure l _ is => !l.consumes || decide is.Nodup
      | _ => true) = true) :
    EventParts d k a (evStep c a e).1 e.valueWrites later (evTempReleases c a k e) := by
  cases e with
  | init x src | share x src _ =>
    exact (leaves names ha src.leaves hw ok).only (Adds.bind c _ x)
  | close x y =>
    exact .empty fun z hz => (Adds.bind c _ x z hz).imp_left ((FirstEvent.leaves c a [.use (wholeOf y) .move]).1.live z)
  | assign p src =>
    have clean : (useLeaves c a src.leaves).2 = [] := by
      simp only [evStep] at ok
      split at ok
      · exact (List.append_eq_nil_iff.mp ok).1
      split at ok <;> first | exact ok | exact (List.append_eq_nil_iff.mp ok).1
    exact assignment p src (leaves names ha src.leaves hw clean)
  | select l v bs cov =>
    have use := leaf (d := d) ha names l (List.all_eq_true.mp hw l List.mem_cons_self)
      (List.append_eq_nil_iff.mp ok).1
    exact use.finish (binders (bs := bs) c _) (covered l cov _ hc)
  | destructure l bs cov =>
    have use := leaf (d := d) ha names l (List.all_eq_true.mp hw l List.mem_cons_self)
      (List.append_eq_nil_iff.mp ok).1
    exact use.finish (binders (bs := bs) c _) (covered l cov _ hc)
  | call _ args writes dest _ =>
    obtain ⟨s, h, adds⟩ := call (d := d) names ha args writes dest hw ok
    exact h.only adds
  | ret src r =>
    let ls := src.flatMap Src.leaves
    have clean : (useLeaves c a ls).2 = [] := by
      cases r
      · exact ok
      · exact (List.append_eq_nil_iff.mp ok).1
    have all : ls.all (protectedMove ([] ++ later)) = true := hw
    cases r <;> exact (leaves names ha ls all clean).only (Adds.same _ _)
  | update p f args writes =>
    cases he : accessRejection c a p
    case some r => simp [evStep, he] at ok
    cases he' : accessRejection c (callStep c a args writes []).1 p
    case some r => simp [evStep, he, he'] at ok
    simp only [evStep, he, he'] at ok ⊢
    obtain ⟨s, h, adds⟩ := call (d := d) names ha args writes [] hw ok
    apply h.only
    intro x hx
    rw [writes_live] at hx
    exact .inl ((adds x hx).resolve_right (by simp))
  | scopeExit scopes =>
    exact .empty fun _ hx => .inl (List.mem_filter.mp hx).1
  | swap p q =>
    apply EventParts.empty
    simp only [evStep]
    split <;> first | exact Adds.same _ _ | exact Adds.of_live (by simp only [writes_live])
  | start _ args _ => exact (leaves names ha args hw ok).only (Adds.same _ _)
  | joinOne x | input x _ => exact .empty (Adds.bind c a x)
  | handle x _ => exact .empty (Adds.bind c a x)
  | atomicBegin => exact .empty (Adds.of_live (AState.bindStates_live _ _))
  | atomicEnd => exact .empty (Adds.of_live rfl)
  | read | decide | test | branch | storeRef | join => exact .empty (Adds.same _ _)
  | formRef =>
    apply EventParts.empty
    simp only [evStep, formRef]
    split <;> exact Adds.of_live rfl
  | formEntries =>
    apply EventParts.empty
    simp only [evStep]
    split <;> exact Adds.of_live rfl
  | formRange =>
    apply EventParts.empty
    simp only [evStep, formRange]
    split
    · exact Adds.same _ _
    · unfold formRef
      split <;> exact Adds.of_live rfl
  | selectRef =>
    apply EventParts.empty
    simp only [evStep]
    split
    · exact Adds.same _ _
    · apply Adds.of_live
      unfold selectRef
      exact Joins.fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)
  | pop p y =>
    apply EventParts.empty
    simp only [evStep, popStep]
    split
    · exact Adds.same _ _
    split <;> intro x hx <;> rcases bound_live hx with hm | rfl
    · rw [writes_live, window_live] at hm
      exact .inl hm
    · exact .inr List.mem_cons_self
    · rw [writes_live] at hm
      exact .inl hm
    · exact .inr List.mem_cons_self


/-! ## Combining the events and final scope exit -/

omit [DecidableEq Ty] in
/-- The exit filters each scope in reverse order. Its input has no
repetition even between two distinct scopes. -/
theorem exit (body : Body Ty) (names : SourceNames body) (a : AState Ty)
    (scopes : List (List String)) (hn : scopes.flatten.Nodup) :
    Separate d ((edgeReleases body a scopes).map fun (x, t) => (bindingLoc x, t))
      (fun q => ∃ x, From d q x ∧ x ∈ a.live ∧ x ∈ scopes.flatten) := by
  induction scopes with
  | nil => exact .nil
  | cons sc scopes ih =>
    rw [List.flatten_cons] at hn
    obtain ⟨hs, ht, hd⟩ := List.nodup_append.mp hn
    have tail := ih ht
    let f := fun x =>
      match body.decl? x with
      | some (t, .own) => if a.live.contains x then some (x, t) else none
      | _ => none
    have head : Separate d ((sc.reverse.filterMap f).map fun (x, t) => (bindingLoc x, t))
        (fun q => ∃ x, From d q x ∧ x ∈ a.live ∧ x ∈ sc) := by
      rw [List.map_filterMap]
      have rev : sc.reverse.Nodup := by
        unfold List.Nodup
        rw [List.pairwise_reverse]
        exact List.Pairwise.imp (fun h => Ne.symm h) hs
      apply indexed rev
        (fun x q => q = Place.binding d.act x)
      · intro x hx r hr q hq
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hr
        change f x = some u at hu
        unfold f at hu
        split at hu <;> try contradiction
        rename_i t he
        split at hu <;> try contradiction
        rename_i hl
        obtain rfl := Option.some.inj hu
        have eq := binding hq
        exact ⟨⟨x, ⟨congrArg Place.root eq, names x (by simp [he])⟩,
          List.contains_iff_mem.mp hl, List.mem_reverse.mp hx⟩, eq⟩
      · intro x y q q' hx hy over
        exact (Root.binding.inj ((congrArg Place.root hx).symm.trans ((covers_root over).symm.trans
          (congrArg Place.root hy)))).2
    simp only [edgeReleases, List.flatMap_cons, List.map_append, List.flatten_cons]
    apply head.roots tail (fun _ _ r ⟨x, hx, rest⟩ => ⟨x, hx.move r, rest⟩)
    · rintro q ⟨x, hx, _, hm⟩ ⟨y, hy, _, hn⟩
      exact hd x hm y hn (hx.unique hy)
    · rintro q ⟨x, hx, hl, hm⟩
      exact ⟨x, hx, hl, List.mem_append.mpr (.inl hm)⟩
    · rintro q ⟨x, hx, hl, hm⟩
      exact ⟨x, hx, hl, List.mem_append.mpr (.inr hm)⟩

/-- In the remaining events a released owner is live already or
written by a remaining event. A temporary carries a remaining index. -/
def Remaining (d : ReleaseSite Ty) (k : Nat) (a : AState Ty) (ws : List String) (q : Place) :=
  (∃ x, From d q x ∧ (x ∈ a.live ∨ x ∈ ws)) ∨ ∃ j, k ≤ j ∧ Temp d j q

omit [DecidableEq Ty] in
theorem combine (h : EventParts d k a b now later rs)
    (g : Separate d ts (Remaining d (k + 1) b later)) :
    Separate d (rs ++ ts) (Remaining d k a (now ++ later)) := by
  apply h.parts.roots g
    (fun _ _ r here => by
      rcases here with ⟨x, hx, rest⟩ | ⟨x, hx, rest⟩
      · exact .inl ⟨x, hx.move r, rest⟩
      · exact .inr ⟨x, r.trans hx, rest⟩)
  · intro q here rest
    rcases here with ⟨x, hx, _, dead, fresh⟩ | ht <;>
      rcases rest with ⟨y, hy, hm⟩ | ⟨j, hj, hjt⟩
    · have eq := hx.unique hy
      subst y
      exact hm.elim dead fresh
    · exact hjt.not_source hx
    · exact ht.not_source hy
    · exact Nat.ne_of_lt hj (ht.unique hjt)
  · intro q here
    rcases here with ⟨x, hx, hl, _⟩ | ht
    · exact .inl ⟨x, hx, .inl hl⟩
    · exact .inr ⟨k, Nat.le_refl _, ht⟩
  · intro q rest
    rcases rest with ⟨x, hx, hl⟩ | ⟨j, hj, ht⟩
    · refine .inl ⟨x, hx, ?_⟩
      rcases hl with hl | hl
      · exact (h.adds x hl).imp_right fun hn => List.mem_append.mpr (.inl hn)
      · exact .inr (List.mem_append.mpr (.inr hl))
    · exact .inr ⟨j, Nat.le_of_succ_le hj, ht⟩

omit [DecidableEq Ty] in
theorem inputs_cons (e : Ev Ty) (es : List (Ev Ty)) :
    releaseEventsFormed (e :: es) =
      (((match e with
        | .scopeExit scopes => decide scopes.flatten.Nodup
        | .select l _ _ is | .destructure l _ is => !l.consumes || decide is.Nodup
        | _ => true) &&
        e.operands.all (protectedMove (e.valueWrites ++ es.flatMap Ev.valueWrites))) &&
        releaseEventsFormed es) := by
  have writes (x : String) : writesBinding (e :: es) x =
      (e.valueWrites ++ es.flatMap Ev.valueWrites).contains x := by
    rw [Bool.eq_iff_iff, writesBinding_iff, List.flatMap_cons]
  simp only [releaseEventsFormed, writes] <;> cases e <;> rfl

theorem node (d : ReleaseSite Ty) (c : Ctx Ty) (names : SourceNames c.body)
    (k : Nat) (a : AState Ty) (es : List (Ev Ty)) (ha : Good a)
    (formed : ∀ e ∈ es, e.referentFormed c = true)
    (inputs : releaseEventsFormed es = true)
    (clean : ∀ pre e post, es = pre ++ (e :: post) →
      (evStep c (pre.foldl (fun s x => (evStep c s x).1) a) e).2 = []) :
    Separate d (nodeReleasesFrom c k a es).1 (Remaining d k a (es.flatMap Ev.valueWrites)) := by
  induction es generalizing k a with
  | nil => exact .nil
  | cons e es ih =>
    rw [inputs_cons] at inputs
    obtain ⟨hp, tail⟩ := Bool.and_eq_true_iff.mp inputs
    obtain ⟨hc, hw⟩ := Bool.and_eq_true_iff.mp hp
    have head := event (d := d) (k := k) (later := es.flatMap Ev.valueWrites)
      ha names e (clean [] e es rfl) hw (by cases e <;> first | exact hc | rfl)
    have hg := ha.event c e ⟨formed _ List.mem_cons_self, by cases e <;> first | trivial | exact fun _ _ => trivial⟩
    have rest := ih (k + 1) _ hg (fun f hf => formed f (List.mem_cons_of_mem _ hf)) tail
      (fun pre f post he => clean (e :: pre) f post (by rw [he]; rfl))
    have both := combine head rest
    cases es with
    | cons f es =>
      cases e <;> simp only [nodeReleasesFrom] <;> exact both
    | nil =>
      cases e <;> simp only [nodeReleasesFrom] <;> try exact both
      rename_i scopes
      have hn : scopes.flatten.Nodup := of_decide_eq_true hc
      exact (exit c.body names a scopes hn).weaken fun q ⟨x, hx, hl, _⟩ =>
        .inl ⟨x, hx, .inl hl⟩

/-! ## Transfer to the machine's release list -/

omit [DecidableEq Ty] in
theorem concrete {rel : List (Place × (Owned → List ObjId))} {P : Place → Prop}
    (h : Separate d rs P)
    (matchesAt : ∀ (i : Nat) q w, rel[i]? = some (q, w) → ∃ r, rs[i]? = some r ∧ d.picks r q) :
    rel.Pairwise fun x y => x.1.covers y.1 = false := by
  induction rel generalizing rs with
  | nil => exact .nil
  | cons x rel ih =>
    obtain ⟨q, w⟩ := x
    obtain ⟨r, hr, hp⟩ := matchesAt 0 q w rfl
    cases rs with
    | nil => contradiction
    | cons y ys =>
      have eq : y = r := Option.some.inj hr
      subst y
      obtain ⟨apart, tail⟩ := List.pairwise_cons.mp h.apart
      refine List.pairwise_cons.mpr ⟨?_, ih (rs := ys) ⟨tail, ?_⟩ ?_⟩
      · rintro ⟨q', w'⟩ hmem
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
        obtain ⟨s, hs, hq⟩ := matchesAt (i + 1) q' w' hi
        exact apart s (List.mem_of_getElem? (show ys[i]? = some s from hs)) q q' hp hq
      · exact fun s hs => h.bound s (List.mem_cons_of_mem _ hs)
      · exact fun i p v hi => matchesAt (i + 1) p v hi

end ExitPlaces

open ExitPlaces in
/-- No pending release of an exit is of the place of an earlier one or of a
place under it. -/
theorem Realized.RunningAt.ordered {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {R : Realized C P Ty} {m : Machine P} {st : Strand P} {f : Frame P} {fn j : Nat}
    (hr : R.RunningAt m st f fn j) (he : releaseInputsFormed R.prog = true)
    {store : Store} {evs : List RowEvent} {ctl : Control P} {rel : List (Place × (Owned → List ObjId))}
    (hrow : R.result m st f = .ok store evs ctl) (hc : ctl.exitReleases = some rel) :
    rel.Pairwise fun x y => x.1.covers y.1 = false := by
  have real := hr.1
  obtain ⟨c, a, nd, hat⟩ := hr.node
  have formed := nodeFormed_of_programFormed real.2.1 hat
  obtain ⟨b, hb, hs, hn, rfl⟩ := nodeAt?_some hat
  have state := Realized.stateAt_of hb hs
  obtain ⟨extra, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
  have good : ExitPlaces.Good a := by
    rw [(pass.atNode lt).before] at hs
    exact Option.some.inj (Option.some.inj hs) ▸ (pass.goodAt lt).1
  have inputs := List.all_eq_true.mp (List.all_eq_true.mp he b (List.mem_of_getElem? hb))
    nd (List.mem_of_getElem? hn)
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := real
  have declared := sourceNames names (List.mem_of_getElem? hb)
  unfold nodeFormed at formed
  have refs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).1).2
  let d : ReleaseSite Ty := ⟨R.tc, R.val m f, store, f.act⟩
  have sep := ExitPlaces.node d (ctxAt R.tc (R.pr fn) b j) declared 0 a nd.evs good
    (List.all_eq_true.mp refs) inputs (hr.accepted hb hn state)
  apply concrete sep
  intro i q w hi
  obtain ⟨l, t, hl, hq, _⟩ := hr.release hrow hc hb hn state i q w hi
  exact ⟨(l, t), hl, hq⟩

theorem releasesOrdered : OnReleaseEdge fun _ rel => rel.Pairwise fun x y => x.1.covers y.1 = false := by
  intro C P Ty _ _ R m st f fn j hr he store evs ctl rel hrow hc
  exact (Realized.RunningAt.of_runs hr).ordered he.1 hrow hc

open ExitPlaces in
/-- STOR-3. No two pending releases of the same exit select the same place. -/
theorem distinctReleases : DistinctReleases := by
  intro C P Ty _ _ R m st f fn j hr he store evs ctl rel hrow hc
  have apart := releasesOrdered C P Ty R m st f fn j hr he store evs ctl rel hrow hc
  exact List.pairwise_map.mpr (apart.imp fun {x y} off eq => by
    rw [← eq, covers_self] at off
    cases off)

end Kernel
