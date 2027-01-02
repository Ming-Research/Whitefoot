module

public import Whitefoot.ArgumentPaths
public import Whitefoot.OwnProofs.NamedLocations

/-! # The judgments of a call under other names of its roots [REF-1, EFF-5]

A comparison between two frames needs their names exchanged. Every notion a
call's proof uses reads the store only from what a root holds, so it is kept
when the store and the machine places are given the other names together.
`Naming` is an exchange of names with its inverse. Only the names of the roots
in question have to agree between the two activations: a cover asks for the
parameters' entry names, and a location for its own root.
-/

@[expose] public section


namespace Kernel.CallProof

/-- Other names of the roots, and the way back. -/
structure Naming (g back : Root → Root) : Prop where
  names : RootMap g
  backs : RootMap back
  left : ∀ r, back (g r) = r
  right : ∀ r, g (back r) = r

theorem Naming.exchange (act : ActId) (home : String → ActId) :
    Naming (swapOwner act home) (swapOwner act home) :=
  ⟨swapOwner_rootMap act home, swapOwner_rootMap act home, swapOwner_twice act home, swapOwner_twice act home⟩

variable {g back : Root → Root}

theorem Naming.symm (N : Naming g back) : Naming back g := ⟨N.backs, N.names, N.right, N.left⟩

theorem Naming.after {g' back' : Root → Root} (N : Naming g back) (N' : Naming g' back') :
    Naming (g' ∘ g) (back ∘ back') where
  names := N'.names.comp N.names
  backs := N.backs.comp N'.backs
  left r := (congrArg back (N'.left (g r))).trans (N.left r)
  right r := (congrArg g' (N.right (back' r))).trans (N'.right r)

theorem Naming.inj (N : Naming g back) (a b : Root) (eq : g a = g b) : a = b := by
  rw [← N.left a, eq, N.left]

theorem Naming.place (N : Naming g back) (p : Place) : (p.renamed g).renamed back = p := by
  simp only [Place.renamed, N.left]

theorem Naming.held (N : Naming g back) (v : Held) : (v.renamed g).renamed back = v := by
  rw [Held.renamed_comp, show back ∘ g = id from funext N.left, Held.renamed_id]

theorem Naming.sel (N : Naming g back) (u : Sel) :
    MemberSelections.renamed back (MemberSelections.renamed g u) = u := by
  cases u with
  | one p => exact congrArg Sel.one (N.place p)
  | elems b es =>
    change Sel.elems ⟨(b.toPlace.renamed g).renamed back, b.start⟩
      ((es.map (Place.renamed g)).map (Place.renamed back)) = _
    have both : Place.renamed back ∘ Place.renamed g = id := funext N.place
    rw [N.place, List.map_map, both, List.map_id]

theorem Naming.store (N : Naming g back) (s : Store) : (s.renamed g).renamed back = s := by
  have same : (s.roots.map fun x => (g x.1, x.2.renamed g)).map (fun x => (back x.1, x.2.renamed back)) =
      s.roots.map id := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => Prod.ext (N.left x.1) (N.held x.2)
  exact congrArg (fun r => { s with roots := r }) (same.trans (List.map_id _))

theorem renamed_comp (h f : Root → Root) (u : Sel) :
    MemberSelections.renamed (h ∘ f) u = MemberSelections.renamed h (MemberSelections.renamed f u) := by
  cases u with
  | one p => rfl
  | elems b es =>
    have both : Place.renamed (h ∘ f) = Place.renamed h ∘ Place.renamed f := rfl
    simp only [MemberSelections.renamed, both, List.map_map]
    rfl

/-! ## Selections as sets of places -/

section
variable (N : Naming g back)
include N

theorem Naming.apart {x y : Sel} (h : x.Apart y) :
    (MemberSelections.renamed g x).Apart (MemberSelections.renamed g y) := by
  have over : ∀ {x y : Sel}, (∀ w ∈ x.reach, ∀ b ∈ y.base?, w.strikes b = false) →
      ∀ w ∈ (MemberSelections.renamed g x).reach, ∀ b ∈ (MemberSelections.renamed g y).base?,
        w.strikes b = false := by
    intro x y h w hw b hb
    rw [MemberSelections.reach] at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    cases y with
    | one => cases hb
    | elems c es =>
      cases hb
      have same : (w'.renamed g).strikes (c.toPlace.renamed g) = w'.strikes c.toPlace := by
        simp only [Place.strikes, Place.covers_renamed N.inj, MemberSelections.frozenRoot N.names]
      exact same.trans (h w' hw' c rfl)
  refine ⟨fun w hw z hz => ?_, over h.2.1, over h.2.2⟩
  rw [MemberSelections.reach] at hw hz
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
  obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
  have same : (w'.renamed g).clashes (z'.renamed g) = w'.clashes z' := by
    simp only [Place.clashes, Place.overlaps_renamed N.inj, MemberSelections.frozenRoot N.names]
  exact same.trans (h.1 w' hw' z' hz')

omit N in
theorem storage_renamed (x : Sel) : (MemberSelections.renamed g x).storage = x.storage.renamed g := by
  cases x <;> rfl

theorem Naming.holds (x : Sel) (w : Place) :
    (MemberSelections.renamed g x).holds (w.renamed g) = x.holds w := MemberSelections.holdsPlace N.inj x w

theorem Naming.clears {x y : Sel} (h : x.clears y) :
    (MemberSelections.renamed g x).clears (MemberSelections.renamed g y) := by
  unfold Sel.clears at h ⊢
  rw [storage_renamed, N.holds, MemberSelections.frozenRoot N.names]
  exact h

theorem Naming.outside {x : Sel} {w : Place} (h : x.Outside w) :
    (MemberSelections.renamed g x).Outside (w.renamed g) := by
  refine ⟨fun cov => ?_, fun b hb eq => ?_⟩
  · rw [storage_renamed, Place.covers_renamed N.inj] at cov
    rw [storage_renamed, h.1 cov]
  · cases x with
    | one => cases hb
    | elems c es =>
      cases hb
      exact h.2 c rfl (MemberSelections.place_inj N.inj eq)

theorem Naming.outside_iff {x : Sel} {w : Place} :
    (MemberSelections.renamed g x).Outside (w.renamed g) ↔ x.Outside w := by
  refine ⟨fun h => ?_, N.outside⟩
  have back := N.symm.outside h
  rwa [N.sel, N.place] at back

omit N in
theorem roots_renamed {x : Sel} {A B : Root → Prop} (h : x.RootsIn A) (imp : ∀ R, A R → B (g R)) :
    (MemberSelections.renamed g x).RootsIn B := by
  refine ⟨fun p hp => ?_, fun b hb => ?_⟩
  · rw [MemberSelections.places] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact imp _ (h.1 p' hp')
  · cases x with
    | one => cases hb
    | elems c es =>
      cases hb
      exact imp _ (h.2 c rfl)

end

/-! ## Selections in a store -/

/-- The same contents with no record of activations. Selections do not
read that record, so a law asking for it applies to every store. -/
def bare (s : Store) : Store := { s with acts := [] }

theorem Naming.bare (N : Naming g back) (s : Store) :
    NamedAs g (fun _ => True) (bare s) (CallProof.bare (s.renamed g)) where
  root r := s.root?_renamed N.inj r
  live r := by
    cases r with
    | binding a x =>
      obtain ⟨b, eq⟩ := N.names.binding a x
      exact (congrArg (CallProof.bare (s.renamed g)).rootExists eq).trans rfl
    | state o => exact (congrArg (CallProof.bare (s.renamed g)).rootExists (N.names.state o)).trans rfl
    | constant o => exact (congrArg (CallProof.bare (s.renamed g)).rootExists (N.names.constant o)).trans rfl
    | frozen o => exact (congrArg (CallProof.bare (s.renamed g)).rootExists (N.names.frozen o)).trans rfl
    | word o => exact (congrArg (CallProof.bare (s.renamed g)).rootExists (N.names.word o)).trans rfl
  held _ _ _ := trivial

variable {T : Type} {s : Store} {a b : ActId} {r : SRoot} {tc : TypeCells T} {v : Valuation}

theorem enters_bare (s : Store) (p q : Place) : p.enters (bare s) q = p.enters s q := by
  rw [Bool.eq_iff_iff, entered_iff, entered_iff]
  constructor <;> exact fun h => h.carry (fun _ h => h) (fun _ _ h _ => h)

theorem step_bare (tc : TypeCells T) (v : Valuation) (s : Store) (u : Sel) (a : StepR T) :
    selStep tc v (bare s) u a = selStep tc v s u a := by
  cases u <;> cases a <;> rfl

section
variable (N : Naming g back)
include N

theorem Naming.step (tc : TypeCells T) (v : Valuation) (x : Sel) (d : StepR T) :
    selStep tc v (s.renamed g) (MemberSelections.renamed g x) d =
      (selStep tc v s x d).map (MemberSelections.renamed g) := by
  have eq := MemberSelections.step (N.bare s) N.names N.inj tc v x d
  rwa [step_bare, step_bare] at eq

theorem Naming.enters (p q : Place) : (p.renamed g).enters (s.renamed g) (q.renamed g) = p.enters s q := by
  rw [← enters_bare, ← enters_bare s]
  exact MemberSelections.enters (N.bare s) N.names N.inj p q

theorem Naming.word (p : Place) (i : Nat) : wordAt (s.renamed g) (p.renamed g) i = wordAt s p i :=
  MemberSelections.word (N.bare s) p i

theorem Naming.desc (p : Place) : descriptor (s.renamed g) (p.renamed g) = descriptor s p :=
  MemberSelections.desc (N.bare s) p

theorem Naming.shape (tc : TypeCells T) (v : Valuation) (x : Sel) (d : StepR T) :
    (MemberSelections.renamed g x).stepShaped tc v (s.renamed g) d = x.stepShaped tc v s d :=
  MemberSelections.shape (N.bare s) tc v x d

theorem Naming.bound (tc : TypeCells T) (v : Valuation) (x : Sel) (d : StepR T) :
    (MemberSelections.renamed g x).stepBound tc v (s.renamed g) d = x.stepBound tc v s d :=
  MemberSelections.bound (N.bare s) tc v x d

/-- The parameters' entry names are the only ones a cover starts at. -/
theorem Naming.param (x : String) (entry : g (.binding a (entryName x)) = .binding b (entryName x)) :
    rootSel (s.renamed g) b (.refParam x) = (rootSel s a (.refParam x)).map (MemberSelections.renamed g) := by
  have eq := s.root?_renamed N.inj (.binding a (entryName x))
  rw [entry] at eq
  simp only [rootSel, eq]
  cases s.root? (.binding a (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

theorem Naming.walk (steps : List (StepR T)) (start : Option Sel) :
    steps.foldl (fun acc d => acc.bind fun x => selStep tc v (s.renamed g) x d)
        (start.map (MemberSelections.renamed g)) =
      (steps.foldl (fun acc d => acc.bind fun x => selStep tc v s x d) start).map (MemberSelections.renamed g) :=
  MemberSelections.walk (N.step tc v) steps start

theorem Naming.path (steps : List (StepR T))
    (root : rootSel (s.renamed g) b r = (rootSel s a r).map (MemberSelections.renamed g)) :
    concretize tc v (s.renamed g) b ⟨r, steps⟩ =
      (concretize tc v s a ⟨r, steps⟩).map (MemberSelections.renamed g) := by
  unfold concretize
  rw [root]
  exact N.walk steps _

theorem Naming.bounds (steps : List (StepR T))
    (root : rootSel (s.renamed g) b r = (rootSel s a r).map (MemberSelections.renamed g)) :
    boundsHold tc v (s.renamed g) b ⟨r, steps⟩ = boundsHold tc v s a ⟨r, steps⟩ := by
  have cut (n : Nat) : concretize tc v (s.renamed g) b ((⟨r, steps⟩ : RPlace T).take n) =
      (concretize tc v s a ((⟨r, steps⟩ : RPlace T).take n)).map (MemberSelections.renamed g) :=
    N.path (steps.take n) root
  have len (n : Nat) : lenOf tc v (s.renamed g) b ((⟨r, steps⟩ : RPlace T).take n) =
      lenOf tc v s a ((⟨r, steps⟩ : RPlace T).take n) := by
    unfold lenOf
    rw [cut]
    cases concretize tc v s a ((⟨r, steps⟩ : RPlace T).take n) with
    | none => rfl
    | some z => cases z <;> simp only [Option.map_some, MemberSelections.renamed, N.word, List.length_map]
  unfold boundsHold boundedIn
  apply congrArg (List.all (List.range steps.length))
  funext n
  dsimp only
  cases steps[n]? with
  | none => rfl
  | some d =>
    cases d <;> first | rfl | simp only [Query.holds, len, cut]
    cases concretize tc v s a ((⟨r, steps⟩ : RPlace T).take n) with
    | none => rfl
    | some z =>
      cases z <;> simp only [Option.map_some, Option.any, MemberSelections.renamed, Sel.pageBound, N.word]

theorem Naming.shapes (steps : List (StepR T))
    (root : rootSel (s.renamed g) b r = (rootSel s a r).map (MemberSelections.renamed g)) :
    shapedAlong tc v (s.renamed g) b ⟨r, steps⟩ = shapedAlong tc v s a ⟨r, steps⟩ := by
  unfold shapedAlong
  apply congrArg (List.all (List.range steps.length))
  funext n
  dsimp only
  cases steps[n]? with
  | none => rfl
  | some d =>
    have cut : concretize tc v (s.renamed g) b ((⟨r, steps⟩ : RPlace T).take n) =
        (concretize tc v s a ((⟨r, steps⟩ : RPlace T).take n)).map (MemberSelections.renamed g) :=
      N.path (steps.take n) root
    simp only [cut]
    cases concretize tc v s a ((⟨r, steps⟩ : RPlace T).take n) with
    | none => rfl
    | some z => exact N.shape tc v z d

variable [DecidableEq T]

theorem Naming.heldPath (steps : List (StepR T))
    (root : rootSel (s.renamed g) b r = (rootSel s a r).map (MemberSelections.renamed g)) :
    (⟨r, steps⟩ : RPlace T).heldAt tc v (s.renamed g) b = (⟨r, steps⟩ : RPlace T).heldAt tc v s a := by
  unfold RPlace.heldAt
  rw [N.bounds steps root, N.shapes steps root]

theorem Naming.stands {steps : List (StepR T)} {y : Sel}
    (root : rootSel (s.renamed g) b r = (rootSel s a r).map (MemberSelections.renamed g)) :
    (⟨r, steps⟩ : RPlace T).Stands tc v (s.renamed g) b y ↔
      ∃ x, y = MemberSelections.renamed g x ∧ (⟨r, steps⟩ : RPlace T).Stands tc v s a x := by
  unfold RPlace.Stands
  rw [N.heldPath steps root, N.path steps root]
  constructor
  · rintro ⟨held, sel⟩
    obtain ⟨x, hx, eq⟩ := Option.map_eq_some_iff.mp sel
    exact ⟨x, eq.symm, held, hx⟩
  · rintro ⟨x, rfl, held, hx⟩
    exact ⟨held, by rw [hx]; rfl⟩

omit [DecidableEq T] in
theorem Naming.below (z : Sel) (t : T) (lo hi : Nat) :
    (MemberSelections.renamed g z).rangeBelow tc (s.renamed g) t lo hi =
      (z.rangeBelow tc s t lo hi).map (MemberSelections.renamed g) := by
  cases z with
  | one q =>
    simp only [MemberSelections.renamed, Sel.rangeBelow, N.desc]
    cases descriptor s q with
    | none => rfl
    | some d =>
      obtain ⟨n, h, c⟩ := d
      simp only [Option.bind_some, RowsAlong.slotPlaces_renamed]
      split <;> rfl
  | elems c es =>
    obtain ⟨q, _ | n⟩ := c
    · rfl
    · refine congrArg (fun l => some (Sel.elems ⟨q.renamed g, some (n + lo)⟩ l)) ?_
      rw [List.map_take, List.map_drop]

theorem Naming.present {steps : List (StepR T)} {y : Sel}
    (root : rootSel (s.renamed g) b r = (rootSel s a r).map (MemberSelections.renamed g))
    (h : (⟨r, steps⟩ : RPlace T).Present tc v (s.renamed g) b y) :
    ∃ x, y = MemberSelections.renamed g x ∧ (⟨r, steps⟩ : RPlace T).Present tc v s a x := by
  rcases h with h | ⟨front, t, lo, hi, z, eq, h, there⟩
  · obtain ⟨x, eq, h⟩ := (N.stands root).mp h
    exact ⟨x, eq, .inl h⟩
  · obtain ⟨z', rfl, held⟩ := (N.stands root).mp h
    rw [N.below] at there
    obtain ⟨x, hx, eq'⟩ := Option.map_eq_some_iff.mp there
    exact ⟨x, eq'.symm, .inr ⟨front, t, lo, hi, z', eq, held, hx⟩⟩

/-! ## Covers -/

section
variable {K : Type} [TypeSys T] [ContractReads K] {ok : String → Prop} {self : Boundary T K} {o : OverlapAt T}

theorem Naming.covers (entry : ∀ x, g (.binding a (entryName x)) = .binding b (entryName x))
    (H : CoversApart ok self o v s a) : CoversApart ok self o v (s.renamed g) b := by
  have root := fun x => N.param (s := s) x (entry x)
  refine ⟨?_, ?_, ?_⟩
  · intro v' w x y xs ys xs' ys' cx cy rx ry ne kx ky write Y hY
    obtain ⟨Y, rfl, atY⟩ := N.present (root y) hY
    obtain ⟨one, two⟩ := H.reached v' w x y xs ys xs' ys' cx cy rx ry ne kx ky write Y atY
    refine ⟨fun X hX => ?_, fun k Z hZ => ?_⟩
    · obtain ⟨X, rfl, atX⟩ := N.present (root x) hX
      exact N.apart (one X atX)
    · obtain ⟨Z, rfl, atZ⟩ := (N.stands (root x)).mp hZ
      exact N.clears (two k Z atZ)
  · intro v' w x y xs ys t p cx cy ne kx ky write last W nf hW
    obtain ⟨W', eq, atW⟩ := (N.stands (root y)).mp hW
    cases W' with
    | elems => cases eq
    | one W' =>
      cases eq
      obtain ⟨one, two, three⟩ := H.removed v' w x y xs ys t p cx cy ne kx ky write last W'
        ((MemberSelections.frozenRoot N.names W').symm.trans nf) atW
      refine ⟨fun k Z plain hZ => ?_, fun X plain hX => ?_, fun k lt plain hW => ?_⟩
      · obtain ⟨Z, rfl, atZ⟩ := (N.stands (root x)).mp hZ
        exact N.outside (one k Z plain atZ)
      · obtain ⟨X, rfl, atX⟩ := (N.stands (root x)).mp hX
        exact N.apart (two X plain atX)
      · obtain ⟨Z, eq, atZ⟩ := (N.stands (root x)).mp hW
        cases Z with
        | elems => cases eq
        | one Z =>
          have same : W' = Z := MemberSelections.place_inj N.inj (Sel.one.inj eq)
          subst same
          exact three k lt plain atZ
  · intro e he cat u hu
    rw [root] at hu
    obtain ⟨u, was, rfl⟩ := Option.map_eq_some_iff.mp hu
    refine roots_renamed (H.constant e he cat u was) fun R no k eq => no k ?_
    exact N.inj _ _ (eq.trans (N.names.constant k).symm)

end

/-! ## Locations -/

section
variable {tg tg' : Nat × String → Option Sel} {l : Loc T}

theorem Naming.walked (x : Sel) (steps : List (StepR T)) :
    stepsHeld tc v (s.renamed g) (MemberSelections.renamed g x) steps = stepsHeld tc v s x steps := by
  induction steps generalizing x with
  | nil => rfl
  | cons d rest ih =>
    simp only [stepsHeld, N.bound, N.shape, N.step]
    cases selStep tc v s x d with
    | none => rfl
    | some y => simp only [Option.map_some, ih]

/-- The recorded target of a loop header is a selection like any other. -/
theorem Naming.locHeld (root : rootSel (s.renamed g) b l.known.root =
      (rootSel s a l.known.root).map (MemberSelections.renamed g))
    (targets : ∀ t, tg' t = (tg t).map (MemberSelections.renamed g)) :
    l.heldAt tc v (s.renamed g) b tg' = l.heldAt tc v s a tg := by
  cases l with
  | path p => exact N.heldPath p.steps root
  | cover p t ss m =>
    simp only [Loc.heldAt, targets]
    rw [show p.heldAt tc v (s.renamed g) b = p.heldAt tc v s a from N.heldPath p.steps root]
    cases tg t with
    | none => rfl
    | some x => simp only [Option.map_some, Option.all_some, N.walked]

theorem Naming.locSelect (root : rootSel (s.renamed g) b l.known.root =
      (rootSel s a l.known.root).map (MemberSelections.renamed g))
    (targets : ∀ t, tg' t = (tg t).map (MemberSelections.renamed g)) :
    l.select tc v (s.renamed g) b tg' = (l.select tc v s a tg).map (MemberSelections.renamed g) := by
  cases l with
  | path p => exact N.path p.steps root
  | cover p t ss m =>
    simp only [Loc.select, targets]
    exact N.walk ss _

theorem Naming.formed (x : Sel) : (MemberSelections.renamed g x).wellFormed = x.wellFormed := by
  have go : ∀ {g back : Root → Root} (_ : Naming g back) (x : Sel), x.wellFormed = true →
      (MemberSelections.renamed g x).wellFormed = true := by
    intro g back N x valid
    cases x with
    | one => rfl
    | elems c es =>
      have ok : (es.all (fun e => e == c.toPlace.below [Layout.slots, e.path.getLastD 0]) &&
        distinctPlaces es) = true := valid
      change ((es.map (Place.renamed g)).all (fun e =>
        e == (c.toPlace.renamed g).below [Layout.slots, e.path.getLastD 0]) &&
          distinctPlaces (es.map (Place.renamed g))) = true
      obtain ⟨slots, diff⟩ := Bool.and_eq_true_iff.mp ok
      refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ?_⟩
      · intro p hp
        obtain ⟨q, mem, rfl⟩ := List.mem_map.mp hp
        exact beq_iff_eq.mpr (congrArg (Place.renamed g) (beq_iff_eq.mp (List.all_eq_true.mp slots q mem)))
      · clear slots ok valid
        induction es with
        | nil => rfl
        | cons p es ih =>
          simp only [distinctPlaces, List.map_cons, Bool.and_eq_true, Bool.not_eq_true'] at diff ⊢
          refine ⟨Bool.eq_false_iff.mpr fun yes => ?_, ih diff.2⟩
          obtain ⟨q, mem, eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
          exact Bool.eq_false_iff.mp diff.1
            (List.contains_iff_mem.mpr (MemberSelections.place_inj N.inj eq ▸ mem))
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun ok => ?_, go N x⟩
  have there := go N.symm _ ok
  rwa [N.sel] at there

theorem Naming.locTarget (root : rootSel (s.renamed g) b l.known.root =
      (rootSel s a l.known.root).map (MemberSelections.renamed g))
    (targets : ∀ t, tg' t = (tg t).map (MemberSelections.renamed g)) :
    l.targetHeld tc v (s.renamed g) b tg' = l.targetHeld tc v s a tg := by
  cases l with
  | path p => rfl
  | cover p t ss m =>
    simp only [Loc.targetHeld, targets]
    cases tg t with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.any_some, N.formed]
      have anchor : concretize tc v (s.renamed g) b p =
          (concretize tc v s a p).map (MemberSelections.renamed g) := N.path p.steps root
      have hit (q : Place) : concretizesB tc v (s.renamed g) b (.cover p t [] m) (q.renamed g) =
          concretizesB tc v s a (.cover p t [] m) q := by
        simp only [concretizesB, anchor]
        cases concretize tc v s a p with
        | none => rfl
        | some z =>
          simp only [Option.map_some, Option.any_some, N.holds, MemberSelections.reach, List.any_map,
            Function.comp_def, N.enters]
      congr 1
      simp only [locSelects, MemberSelections.places, List.all_map, Function.comp_def, hit]
      congr 1
      cases x with
      | one => rfl
      | elems c es =>
        simp only [MemberSelections.renamed, Sel.base?]
        rw [show concretizesB tc v (s.renamed g) b (.cover p t [] m) (c.toPlace.renamed g) =
          concretizesB tc v s a (.cover p t [] m) c.toPlace from hit c.toPlace, anchor]
        congr 1
        cases concretize tc v s a p with
        | none => rfl
        | some z =>
          cases z with
          | one => rfl
          | elems d _ =>
            change (d.toPlace.renamed g == c.toPlace.renamed g && d.keyed == c.keyed) =
              (d.toPlace == c.toPlace && d.keyed == c.keyed)
            refine congrArg (· && (d.keyed == c.keyed)) (Bool.eq_iff_iff.mpr ⟨fun eq => ?_, fun eq => ?_⟩)
            · exact beq_iff_eq.mpr (MemberSelections.place_inj N.inj (beq_iff_eq.mp eq))
            · exact beq_iff_eq.mpr (congrArg (Place.renamed g) (beq_iff_eq.mp eq))

end

end

#print axioms Naming.covers
#print axioms Naming.locTarget

end Kernel.CallProof
