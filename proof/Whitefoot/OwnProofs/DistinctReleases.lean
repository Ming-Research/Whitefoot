import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Joins
import Std.Data.String.ToNat

/-!
# Part L4, block G, part 5. Distinct places on an edge [STOR-3]

Each move out of a field releases siblings at different depths and
the owner itself. The owner then stays dead through the exit. The
other releases name live owners or event-specific temporaries.
Compare the places selected in the store after the row, before any
pending release. Selection here needs no assumption of occupancy.
-/

namespace Kernel
namespace ExitPlaces

variable {Ty : Type}

structure Site (Ty : Type) where
  tc : TypeCells Ty
  val : Valuation
  store : Store
  act : ActId

abbrev Release (Ty : Type) := Loc Ty × Ty

def Site.picks (d : Site Ty) (r : Release Ty) (q : Place) :=
  concretizesB d.tc d.val d.store d.act r.1 q = true

/-- A list with pairwise separate selections and a bound on where they lie. -/
structure Separate (d : Site Ty) (rs : List (Release Ty)) (P : Place → Prop) : Prop where
  apart : rs.Pairwise fun r s => ∀ q, d.picks r q → d.picks s q → False
  bound : ∀ r ∈ rs, ∀ q, d.picks r q → P q

variable {d : Site Ty} {rs ss : List (Release Ty)} {P Q U : Place → Prop}

theorem Separate.nil : Separate d [] P := ⟨.nil, by simp⟩

theorem Separate.one {r : Release Ty} (h : ∀ q, d.picks r q → P q) :
    Separate d [r] P :=
  ⟨by simp, fun _ hr => List.mem_singleton.mp hr ▸ h⟩

theorem Separate.weaken (h : Separate d rs P) (f : ∀ q, P q → Q q) : Separate d rs Q :=
  ⟨h.apart, fun r hr q hq => f q (h.bound r hr q hq)⟩

theorem Separate.append (h : Separate d rs P) (g : Separate d ss Q)
    (disj : ∀ q, P q → Q q → False) (left : ∀ q, P q → U q) (right : ∀ q, Q q → U q) :
    Separate d (rs ++ ss) U := by
  refine ⟨List.pairwise_append.mpr ⟨h.apart, g.apart, ?_⟩, ?_⟩
  · exact fun r hr s hs q hq hq' => disj q (h.bound r hr q hq) (g.bound s hs q hq')
  · intro r hr q hq
    rcases List.mem_append.mp hr with hm | hm
    · exact left q (h.bound r hm q hq)
    · exact right q (g.bound r hm q hq)

/-- Each selected place determines the index that produced it, even
when some indices produce no release. -/
theorem indexed {α : Type} {xs : List α} {f : α → Option (Release Ty)}
    (hn : xs.Nodup) (atIndex : α → Place → Prop)
    (hits : ∀ i ∈ xs, ∀ r, f i = some r → ∀ q, d.picks r q → P q ∧ atIndex i q)
    (inj : ∀ i j q, atIndex i q → atIndex j q → i = j) :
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
        intro s hs q hq hq'
        obtain ⟨j, hj, hj'⟩ := List.mem_filterMap.mp hs
        have eq := inj i j q (hits i (by simp) r he q hq).2
          (hits j (List.mem_cons_of_mem _ hj) s hj' q hq').2
        exact hi (eq ▸ hj)
  · intro r hr q hq
    obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hr
    exact (hits i hi r he q hq).1

theorem binding {x : String} {t : Ty} {q : Place}
    (h : d.picks (bindingLoc x, t) q) : q = Place.binding d.act x := by
  simpa [Site.picks, bindingLoc, concretizesB, concretize, rootSel, Sel.places] using h

/-! ## The siblings of one moved field -/

def AtPath (d : Site Ty) (x : String) (pre : List (StepR Ty)) (p : Place) :=
  concretize d.tc d.val d.store d.act ⟨.binding x, pre⟩ = some (.one p)

theorem AtPath.next {x : String} {pre : List (StepR Ty)} {p : Place} (h : AtPath d x pre p)
    {s : StepR Ty} {i : Nat} (hs : selStep d.tc d.val d.store (.one p) s = some (.one (p.below [i]))) :
    AtPath d x (pre ++ [s]) (p.below [i]) := by
  unfold AtPath concretize at h ⊢
  simp only [List.foldl_append, h, List.foldl_cons, Option.bind_some, hs, List.foldl_nil]

def NextLevel (p q : Place) := q.root = p.root ∧ q.path.length = p.path.length + 1

def Deeper (p q : Place) := q.root = p.root ∧ p.path.length < q.path.length

theorem children {x : String} {pre : List (StepR Ty)} {p : Place} (hp : AtPath d x pre p)
    (fs : List Ty) (i : Nat) (step : Nat → StepR Ty)
    (hs : ∀ j, selStep d.tc d.val d.store (.one p) (step j) = some (.one (p.below [j]))) :
    Separate d ((List.range fs.length).filterMap fun k =>
      if k == i then none else (fs[k]?).map fun t =>
        (Loc.path ⟨.binding x, pre ++ [step k]⟩, t)) (NextLevel p) := by
  apply indexed List.nodup_range (fun j q => q = p.below [j])
  · intro j _ r hr q hq
    split at hr
    · contradiction
    obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp hr
    have h := hp.next (hs j)
    unfold AtPath at h
    have eq : q = p.below [j] := by
      simpa [Site.picks, concretizesB, h, Sel.places] using hq
    exact ⟨by simp [eq, NextLevel, Place.below], eq⟩
  · intro j k q hj hk
    simpa [Place.below] using congrArg Place.path (hj.symm.trans hk)

theorem levels {p : Place} {i : Nat} (h : Separate d rs (NextLevel p))
    (g : Separate d ss (Deeper (p.below [i]))) : Separate d (rs ++ ss) (Deeper p) := by
  apply h.append g
  · intro q he hl
    simp only [Deeper, Place.below, List.length_append, List.length_singleton, he.2] at hl
    exact Nat.lt_irrefl _ hl.2
  · exact fun _ hq => ⟨hq.1, hq.2.symm ▸ Nat.lt_succ_self _⟩
  · intro q hq
    exact ⟨hq.1, Nat.lt_trans (by simp [Place.below]) hq.2⟩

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
    have next : ∀ rs, Separate d rs (NextLevel p) → Separate d rs (Deeper p) := by
      intro rs h
      exact h.weaken fun q hq => ⟨hq.1, by rw [hq.2]; exact Nat.lt_succ_self _⟩
    cases s with
    | deref => exact absurd List.mem_cons_self hn
    | field i =>
      have h := children hp (c.tc.fields t) i StepR.field (fun _ => rfl)
      cases hw : stepTy c.tc t (.field i) <;> simp only [siblingReleases.go, hw]
      · exact next _ h
      · exact levels h (tail _ i rfl)
    | payload v i =>
      have h := children hp (((c.tc.variants t)[v]?).getD []) i (StepR.payload v) (fun _ => rfl)
      cases hw : stepTy c.tc t (.payload v i) <;> simp only [siblingReleases.go, hw]
      · exact next _ h
      · exact levels h (tail _ i rfl)
    | measure i =>
      cases hw : stepTy c.tc t (.measure i) <;> simp only [siblingReleases.go, hw]
      · exact Separate.nil
      · exact levels Separate.nil (tail _ i rfl)
    | _ => simp [StepR.isSlot] at hs


/-! ## Moves in operand order -/

def SourceNames (b : Body Ty) : Prop :=
  ∀ x, (b.decl? x).isSome = true → machineName x = false

theorem sourceNames {prog : Program Ty} {b : Body Ty} (h : namesFormed prog = true)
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

def From (d : Site Ty) (q : Place) (x : String) :=
  q.root = .binding d.act x ∧ machineName x = false

theorem From.unique {q : Place} {x y : String} (hx : From d q x) (hy : From d q y) : x = y :=
  (Root.binding.inj (hx.1.symm.trans hy.1)).2

/-- A projected move cannot be followed by a whole write to that owner
in this row. Whole moves have no sibling or shell release. -/
def protectedMove (ws : List String) : Leaf Ty → Bool
  | .use ⟨.binding x, _ :: _⟩ .move => !ws.contains x
  | _ => true

structure Uses (d : Site Ty) (ws : List String) (a b : AState Ty) (rs : List (Release Ty)) : Prop where
  sub : ∀ x ∈ b.live, x ∈ a.live
  parts : Separate d rs fun q => ∃ x, From d q x ∧ x ∈ a.live ∧ x ∉ b.live ∧ x ∉ ws

variable {ws : List String} {a b z : AState Ty} {c : Ctx Ty}

theorem Uses.same : Uses d ws a a [] := ⟨fun _ h => h, .nil⟩

theorem Uses.append (h : Uses d ws a b rs) (g : Uses d ws b z ss) :
    Uses d ws a z (rs ++ ss) := by
  refine ⟨fun x hx => h.sub x (g.sub x hx), h.parts.append g.parts ?_ ?_ ?_⟩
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
        unfold accessRejection at hok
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
          (fun _ hq eq => Nat.lt_irrefl _ (eq ▸ hq.2))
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
          simp only [useLeaf, h, hc, leafSiblings]
          split
          · exact .same
          · exact moved ha names p hw h hc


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

theorem bound_live {x y : String} (h : x ∈ (a.bind y).live) : x ∈ a.live ∨ x = y := by
  unfold AState.bind at h
  split at h
  · exact .inl h
  · simpa using h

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
    (args : List (Arg Ty)) (writes : List (RPlace Ty)) (dest : Option String)
    (hw : (ownOperands args).all (protectedMove ws) = true)
    (ok : (callStep c a args writes dest).2 = []) :
    ∃ s, Uses d ws a s (args.flatMap (argParts c)) ∧
      Adds s (callStep c a args writes dest).1 dest.toList := by
  let f := fun (acc : AState Ty × List OwnRejection) (arg : Arg Ty) =>
    match arg with
    | .own l => ((useLeaf c acc.1 l).1, acc.2 ++ (useLeaf c acc.1 l).2)
    | .ref p => (acc.1, acc.2 ++ (formationRejection c acc.1 p).toList)
  let s := (args.foldl f (a, [])).1
  have clean : (args.foldl f (a, [])).2 = [] := by
    cases dest <;> exact (List.append_eq_nil_iff.mp ok).1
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
        match k with
        | .removes => false
        | .inserts => ((windowBound xl t).map c.after).getD false) w
    have hout : out.live = s.live := by
      unfold out
      apply Joins.fold_inv (fun u : AState Ty => u.live = s.live) hwrites
      rintro u h ⟨x, t, k⟩ _
      exact (window_live c u x t _).trans h
    intro x hx
    cases dest with
    | none => exact .inl (hout ▸ (show x ∈ out.live from hx))
    | some y =>
      change x ∈ ((writeEffect c out (wholeOf y)).bind y).live at hx
      rcases bound_live hx with hm | rfl
      · rw [writes_live, hout] at hm
        exact .inl hm
      · exact .inr (by simp)


/-! ## Temporaries and whole owners -/

end ExitPlaces
namespace ExitPlaces

variable {Ty : Type} {d : Site Ty} {k : Nat}

def TempName (k : Nat) (x : String) := x = tempName "old" k ∨ ∃ i, x = coverName k i

def Temp (d : Site Ty) (k : Nat) (q : Place) := ∃ x, q.root = .binding d.act x ∧ TempName k x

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
    show "old".toList = ['o', 'l', 'd'] by decide,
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
      simp [List.takeWhile, Ne.symm hu.1, ih hu.2]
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
  · exact absurd he (old_ne_cover ..)
  · exact absurd he.symm (old_ne_cover ..)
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
    · intro i j q ei ej
      have he := (Root.binding.inj (congrArg Place.root (ei.symm.trans ej))).2
      exact Nat.repr_inj.mp ((String.append_right_inj ("$" ++ ("cov" ++ toString k ++ "_"))).mp he)
  · exact .nil

