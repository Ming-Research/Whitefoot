import Whitefoot.TypeProof.Rows
import Whitefoot.TypeProof.ScopeTypes

/-! # TYPE-9 placement

A summary records a refusal and the parameter positions that still have
to be checked. Each comes from a finite path. Conversely, at a fixed point
an accepted type stays accepted along every such path, even when the set
of instantiated types is infinite.
-/

namespace Kernel.L3.Placement

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy}
  {t u v : Ty} {s p q : ValuePlace} {ctx : List Bound} {nc : Nat}

private theorem trans (a : PlaceReach inv t s u p) (b : PlaceReach inv u p v q) :
    PlaceReach inv t s v q := by
  induction a with
  | refl => exact b
  | step _ _ _ _ _ _ mem _ ih => exact .step _ _ _ _ _ _ mem (ih b)

private theorem domain (decls : Declarations inv) (ok : ArgumentType inv ctx nc t)
    (path : PlaceReach inv t s u p) : ArgumentType inv ctx nc u := by
  induction path with
  | refl => exact ok
  | step _ _ _ _ _ _ mem _ ih => exact ih (Scope.part decls ok mem)

/-- The field steps use the same substitution as owned parts. The other
nonempty steps select the first argument, wrapping a map entry in Option. -/
private theorem steps (decls : Declarations inv) (ok : Applied inv (.named id ts cs fs))
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    placeStepTys inv ((Ty.named id ts cs fs).subst σ ρ φ) =
      (placeStepTys inv (.named id ts cs fs)).map (fun x => (x.1.subst σ ρ φ, x.2)) := by
  have row := cellsCommuteWithSubstitution inv (.named id ts cs fs) σ ρ φ (by simp)
  have owned := PartTypes.ownedStep_subst decls ok σ ρ φ
  simp only [Ty.subst, substList_eq_map] at row
  simp only [Ty.subst, substList_eq_map, ownedStepTys, placeStepTys, row] at owned ⊢
  cases e : (rowOf inv (.named id ts cs fs)).parts
  case fieldsOwned | payloadFieldsOwned =>
    simp only [e, partsStepTys] at owned
    simp only [owned, List.map_map, Function.comp_def]
  all_goals cases ts <;> rfl

private theorem replay (decls : Declarations inv) (ok : ArgumentType inv ctx nc t)
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (path : PlaceReach inv t s u p) :
    PlaceReach inv (t.subst σ ρ φ) s (u.subst σ ρ φ) p := by
  induction path with
  | refl => exact .refl _ _
  | step x a y b z c mem _ ih =>
    refine .step _ _ _ _ _ _ ?_ (ih (Scope.part decls ok mem))
    cases x with
    | named =>
      rw [steps decls ok.1]
      exact List.mem_map.mpr ⟨(y, b), mem, rfl⟩
    | _ => cases mem

private def variables (n : Nat) := (List.range n).map Ty.param

private theorem variables_get (n j : Nat) :
    (variables n).getD j (.param j) = .param j := by
  by_cases h : j < (List.range n).length
  · simp [variables, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [variables, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- With identity type arguments no path can continue inside a parameter.
This recovers the path before specializing the const arguments. -/
private theorem recover (decls : Declarations inv) (ok : ArgumentType inv ctx nc t)
    (n : Nat) (ρ : List CArg) {φ : List FnTy} {j : Nat}
    (path : PlaceReach inv (t.subst (variables n) ρ φ) s (.param j) p) :
    PlaceReach inv t s (.param j) p := by
  generalize h : t.subst (variables n) ρ φ = x at path
  generalize hj : Ty.param j = y at path
  induction path generalizing t with
  | refl =>
    rw [← hj] at h ⊢
    cases t <;> simp only [Ty.subst, variables_get] at h <;> cases h
    exact .refl _ _
  | step x a y b z c mem _ ih =>
    subst x
    cases t with
    | param =>
      rw [Ty.subst, variables_get] at mem
      cases mem
    | named =>
      rw [steps decls ok.1] at mem
      obtain ⟨⟨child, site⟩, edge, eq⟩ := List.mem_map.mp mem
      cases eq
      exact .step _ _ _ _ _ _ edge (ih (Scope.part decls ok edge) rfl hj)
    | _ => cases mem

/-! ## The generic instance at a key -/

private theorem mask_mem (xs : List Bool) : xs ∈ allMasks xs.length := by
  induction xs with
  | nil => simp [allMasks]
  | cons b xs ih =>
    rw [List.length_cons, allMasks]
    refine List.mem_flatMap.mpr ⟨xs, ih, ?_⟩
    cases b <;> simp

private theorem key_mem (ok : Applied inv (.named id ts cs fs)) :
    (id, capOf cs) ∈ keys inv := by
  obtain ⟨⟨d, found, _, count, _⟩, _⟩ := applied_named.mp ok
  apply List.mem_flatMap.mpr
  refine ⟨(id, d), find_mem found, List.mem_map.mpr ⟨capOf cs, ?_, rfl⟩⟩
  cases cs with
  | nil => simp [capOf, capsOf]
  | cons a cs =>
    have h := count.resolve_right (by simp)
    have mem := mask_mem ((a :: cs).map CArg.isZero)
    rw [List.length_map, h] at mem
    have pos : d.cparams ≠ 0 := by rw [← h]; simp
    simpa [capOf, capsOf, pos] using mem

private theorem cap_length (cs : List CArg) : (capArgs (capOf cs)).length = cs.length := by
  cases cs <;> simp [capArgs, capOf]

private theorem cap_scope (cs : List CArg) (a : CArg) (ha : a ∈ capArgs (capOf cs)) :
    ConstScoped cs.length a := by
  cases cs with
  | nil => cases ha
  | cons x xs =>
    obtain ⟨⟨j, b⟩, hj, rfl⟩ := List.mem_map.mp ha
    have lt := List.mem_range.mp (List.of_mem_zip hj).1
    cases b <;> simp [ConstScoped] <;> simpa using lt

private theorem cap_subst (cs : List CArg) :
    (capArgs (capOf cs)).map (CArg.subst cs) = cs := by
  apply List.ext_getElem
  · simp [cap_length]
  intro j _ hj
  cases cs with
  | nil => cases hj
  | cons x xs =>
    simp only [capOf, capArgs, List.getElem_map, List.getElem_zip, List.getElem_range]
    split
    · rename_i zero
      generalize (x :: xs)[j] = a at zero ⊢
      cases a with
      | lit n => cases n <;> first | rfl | contradiction
      | _ => contradiction
    · simp only [CArg.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]

private theorem key_domain (ok : Applied inv (.named id ts cs fs)) :
    ArgumentType inv (List.replicate ts.length .none) cs.length (keyTy inv (id, capOf cs)) := by
  obtain ⟨⟨d, hd, nt, count, nf⟩, _⟩ := applied_named.mp ok
  simp only [keyTy, hd, Option.map_some, Option.getD_some, ← nt]
  refine ArgumentType.named ?_ ?_ (cap_scope cs) ?_
  · refine ⟨d, hd, by simpa using nt, ?_, by simp⟩
    rcases count with hc | ⟨rfl, form⟩
    · exact .inl ((cap_length cs).trans hc)
    · exact .inr ⟨rfl, form⟩
  · intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    exact ArgumentType.param (by simpa using List.mem_range.mp hj)
  · intro g hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    exact ⟨trivial, trivial⟩

private theorem key_fns (ok : Applied inv (.named id ts cs fs)) :
    ∀ k ∈ (keyTy inv (id, capOf cs)).fnParams, k < fs.length := by
  obtain ⟨⟨d, hd, _, _, nf⟩, _⟩ := applied_named.mp ok
  simp only [keyTy, hd, Option.map_some, Option.getD_some]
  intro k hk
  rcases mem_fnParams_named.mp hk with ⟨t, ht, hk⟩ | ⟨g, hg, hk⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    simp [Ty.fnParams] at hk
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have same : k = j := by simpa [FnTy.fnParams] using hk
    rw [nf, same]
    exact List.mem_range.mp hj

private theorem key_subst (ok : Applied inv (.named id ts cs fs)) (us : List Ty)
    (len : us.length = ts.length) :
    (keyTy inv (id, capOf cs)).subst us cs fs = .named id us cs fs := by
  obtain ⟨⟨d, hd, nt, _, nf⟩, _⟩ := applied_named.mp ok
  simp only [keyTy, hd, Option.map_some, Option.getD_some, ← nt, ← len, ← nf, Ty.subst,
    cap_subst, (PartTypes.vars_subst us cs fs).1, (PartTypes.vars_subst us cs fs).2.2]

private theorem instances : PlacementHoldsInInstances := by
  intro inv d σ cs fs s p k decls ok bound path
  have start := key_subst ok (variables σ.length) (by simp [variables])
  change PlaceReach inv (.named d (variables σ.length) cs fs) s (.param k) p at path
  rw [← start] at path
  have r := replay decls (key_domain ok) σ cs fs
    (recover decls (key_domain ok) σ.length cs path)
  rw [key_subst ok σ rfl, Ty.subst] at r
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some] using r

/-! ## Reading the two folds in a summary -/

private abbrev Key := DeclId × Cap
private abbrev code (j : Nat) (s : ValuePlace) := j * siteCount + s.idx
private abbrev atSite (inv : Inventory) (S : PlaceTable) (t : Ty) (s : ValuePlace) :=
  (placeSums inv S t).getD s.idx {}

private theorem at_index {α : Type} (f : ValuePlace → α) (s : ValuePlace) (d : α) :
    (ValuePlace.all.map f).getD s.idx d = f s := by cases s <;> rfl

private theorem decode (j : Nat) (s : ValuePlace) :
    code j s / siteCount = j ∧ code j s % siteCount = s.idx := by
  have lt : s.idx < siteCount := by cases s <;> decide
  simp only [code, siteCount] at *
  omega

private theorem unique_code {i j : Nat} (eq : code i s = code j p) : i = j ∧ s = p := by
  obtain ⟨a, b⟩ := decode i s
  rw [eq, (decode j p).1] at a
  rw [eq, (decode j p).2] at b
  refine ⟨a.symm, ?_⟩
  have h := at_index (fun x => x) p .binding
  rw [b, at_index] at h
  exact h

private def argument (inv : Inventory) (S : PlaceTable) (ts : List Ty) (n : Nat) : PlaceSum :=
  ((placeSumsList inv S ts).getD (n / siteCount) []).getD (n % siteCount) {}

private theorem arg_at (S : PlaceTable) (j : Nat) (s : ValuePlace) (hj : j < ts.length) :
    argument inv S ts (code j s) = atSite inv S (ts.getD j (.param j)) s := by
  have list : placeSumsList inv S ts = ts.map (placeSums inv S) := by
    clear hj
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [placeSumsList, ih, List.map_cons]
  simp only [argument, (decode j s).1, (decode j s).2, list, atSite,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some]

private def specialize (a : PlaceSum) (ts : List Ty) (cs : List CArg) (fs : List FnTy) : PlaceSum :=
  { refused := a.refused.map fun (u, p) => (u.subst ts cs fs, p) }

private def combine {α : Type} (f : α → PlaceSum) (start : PlaceSum) (xs : List α) :=
  xs.foldl (fun acc x => acc.join (f x)) start

private theorem named (S : PlaceTable) (s : ValuePlace) :
    atSite inv S (.named id ts cs fs) s =
      (ownPlaceSum inv (.named id ts cs fs) s).join
        (combine (argument inv S ts) (specialize (S.get (id, capOf cs)) ts cs fs)
          (S.get (id, capOf cs)).needs) := by
  simp only [atSite, placeSums, at_index]
  rfl

private theorem param (inv : Inventory) (S : PlaceTable) (j : Nat) (s : ValuePlace) :
    atSite inv S (.param j) s = { needs := [code j s] } := by
  rw [atSite, placeSums, at_index]

private def found (inv : Inventory) (S : PlaceTable) (k : Key) :=
  combine (fun x : Ty × ValuePlace => atSite inv S x.1 x.2) {}
    (placeStepTys inv (keyTy inv k))

private theorem lookup (ks : List Key) (f : Key → PlaceSum) (k : Key) (hk : k ∈ ks) :
    PlaceTable.get (ks.map fun x => (x, f x)) k = f k := by
  induction ks with
  | nil => cases hk
  | cons x xs ih =>
    by_cases eq : x = k
    · subst x
      simp [PlaceTable.get]
    · simp only [List.mem_cons, Ne.symm eq, false_or] at hk
      simpa [PlaceTable.get, eq] using ih hk

private theorem round_get (S : PlaceTable) {k : Key} (hk : k ∈ keys inv) :
    (placeRound inv S).get k =
      { found inv S k with refused := (S.get k).refused <|> (found inv S k).refused } := by
  unfold placeRound
  exact lookup (keys inv) (fun x =>
    { found inv S x with refused := (S.get x).refused <|> (found inv S x).refused }) k hk

private theorem mem_insert (i j : Nat) (xs : List Nat) :
    i ∈ insertSorted j xs ↔ i = j ∨ i ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    rw [insertSorted]
    split
    · exact List.mem_cons
    split
    · subst j
      simp
    simp only [List.mem_cons, ih, or_left_comm]

private theorem mem_union (i : Nat) (xs ys : List Nat) :
    i ∈ unionSorted xs ys ↔ i ∈ xs ∨ i ∈ ys := by
  unfold unionSorted
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, mem_insert, List.mem_cons, or_assoc, or_left_comm]

/-! ## Every fact accumulated by the iteration has a path -/

private structure Sound (inv : Inventory) (t : Ty) (s : ValuePlace) (a : PlaceSum) : Prop where
  fault : ∀ u p, a.refused = some (u, p) →
    PlaceReach inv t s u p ∧ (rowOf inv u).placement.admits p = false
  need : ∀ n ∈ a.needs, ∃ j p, n = code j p ∧ PlaceReach inv t s (.param j) p

private def TableSound (inv : Inventory) (S : PlaceTable) : Prop :=
  ∀ k ∈ keys inv, ∀ ctx nc, ArgumentType inv ctx nc (keyTy inv k) →
    ∀ s, Sound inv (keyTy inv k) s (S.get k)

variable {a b : PlaceSum} {S : PlaceTable}

private theorem empty_sound : Sound inv t s {} :=
  ⟨by intros; contradiction, by intros; contradiction⟩

private theorem own_sound : Sound inv t s (ownPlaceSum inv t s) := by
  unfold ownPlaceSum
  split
  · exact empty_sound
  · rename_i no
    refine ⟨?_, by intros; contradiction⟩
    intro u p h
    cases h
    exact ⟨.refl _ _, by simpa using no⟩

private theorem Sound.join (ha : Sound inv t s a) (hb : Sound inv t s b) :
    Sound inv t s (a.join b) := by
  constructor
  · intro v q eq
    cases e : a.refused with
    | none => exact hb.fault v q (by simpa [PlaceSum.join, e] using eq)
    | some pair =>
      apply ha.fault
      simpa [PlaceSum.join, e] using eq
  · intro n hn
    exact ((mem_union n a.needs b.needs).mp hn).elim (ha.need n) (hb.need n)

private theorem Sound.fold {α : Type} {f : α → PlaceSum} {xs : List α}
    (start : Sound inv t s a) (next : ∀ x ∈ xs, Sound inv t s (f x)) :
    Sound inv t s (combine f a xs) := by
  unfold combine
  induction xs generalizing a with
  | nil => exact start
  | cons x xs ih =>
    exact ih (start.join (next x List.mem_cons_self))
      (fun y hy => next y (List.mem_cons_of_mem x hy))

private theorem Sound.before (path : PlaceReach inv t s u p) (h : Sound inv u p a) :
    Sound inv t s a := by
  constructor
  · intro v q eq
    obtain ⟨r, no⟩ := h.fault v q eq
    exact ⟨trans path r, no⟩
  · intro n hn
    obtain ⟨j, q, e, r⟩ := h.need n hn
    exact ⟨j, q, e, trans path r⟩

private theorem demand (decls : Declarations inv) (table : TableSound inv S)
    (ok : Applied inv (.named id ts cs fs)) (s : ValuePlace)
    {n : Nat} (hn : n ∈ (S.get (id, capOf cs)).needs) :
    ∃ j p, n = code j p ∧ j < ts.length ∧
      PlaceReach inv (.named id ts cs fs) s (ts.getD j (.param j)) p := by
  have key := key_domain ok
  obtain ⟨j, p, e, path⟩ := (table _ (key_mem ok) _ _ key s).need n hn
  have lt := (domain decls key path).2.1 j (by simp [Ty.paramsIn])
  have r := replay decls key ts cs fs path
  rw [key_subst ok ts rfl, Ty.subst] at r
  exact ⟨j, p, e, by simpa using lt, r⟩

private theorem site_sound (decls : Declarations inv) (table : TableSound inv S)
    (ok : Applied inv t) (s : ValuePlace) : Sound inv t s (atSite inv S t s) := by
  induction t using tyInduction generalizing s with
  | param j =>
    rw [param]
    refine ⟨by intros; contradiction, ?_⟩
    intro n hn
    exact ⟨j, s, List.mem_singleton.mp hn, .refl _ _⟩
  | named id ts cs fs ih =>
    rw [named]
    refine own_sound.join (Sound.fold ?_ ?_)
    · refine ⟨?_, by intros; contradiction⟩
      intro u p eq
      obtain ⟨⟨v, q⟩, hv, same⟩ := Option.map_eq_some_iff.mp eq
      have key := key_domain ok
      obtain ⟨path, no⟩ := (table _ (key_mem ok) _ _ key s).fault v q hv
      cases same
      have r := replay decls key ts cs fs path
      rw [key_subst ok ts rfl] at r
      refine ⟨r, ?_⟩
      have nonparam : ∀ k, v ≠ .param k := by
        rintro k rfl
        contradiction
      rw [cellsCommuteWithSubstitution inv v ts cs fs nonparam]
      exact no
    · intro n hn
      obtain ⟨j, p, rfl, lt, path⟩ := demand decls table ok s hn
      rw [arg_at S j p lt]
      have mem := getD_mem lt (.param j)
      exact Sound.before path (ih _ mem ((applied_named.mp ok).2.1 _ mem) p)
  | _ =>
    rw [atSite, placeSums, at_index]
    exact own_sound

private theorem round_sound (decls : Declarations inv) (table : TableSound inv S) :
    TableSound inv (placeRound inv S) := by
  intro k hk ctx nc ok s
  have old := table k hk ctx nc ok s
  have new : Sound inv (keyTy inv k) s (found inv S k) := by
    apply Sound.fold empty_sound
    rintro ⟨u, p⟩ mem
    exact Sound.before (.step _ _ _ _ _ _ mem (.refl _ _))
      (site_sound decls table (Scope.part decls ok mem).1 p)
  rw [round_get S hk]
  refine ⟨?_, new.need⟩
  intro u p eq
  cases e : (S.get k).refused with
  | none => exact new.fault u p (by simpa [e] using eq)
  | some pair => exact old.fault u p (by simpa [e] using eq)

private theorem summaries_sound (decls : Declarations inv) : TableSound inv (placeSummaries inv) := by
  have iter (n : Nat) (S : PlaceTable) (h : TableSound inv S) :
      TableSound inv (iterateRounds (placeRound inv) n S) := by
    induction n generalizing S with
    | zero => exact h
    | succ n ih =>
      rw [iterateRounds]
      split
      · exact h
      · exact ih _ (round_sound decls h)
  apply iter
  intro k hk ctx nc _ s
  rw [lookup _ (fun _ => ({} : PlaceSum)) k hk]
  exact empty_sound

private theorem summary_fault (decls : Declarations inv) (ok : Applied inv t)
    (eq : (placeSumAt inv t s).refused = some (u, p)) :
    PlaceReach inv t s u p ∧ (rowOf inv u).placement.admits p = false :=
  (site_sound decls (summaries_sound decls) ok s).fault u p eq

/-- The walk over parts a path reaches names one a path reaches. -/
private theorem walk_fault {n : Nat} {queue : List (Ty × ValuePlace)} {seen : List Ty}
    (reached : ∀ v q, (v, q) ∈ queue → PlaceReach inv t s v q)
    (eq : firstRefusedPart inv n queue seen = some (u, p)) :
    PlaceReach inv t s u p ∧ (rowOf inv u).placement.admits p = false := by
  induction n generalizing queue seen with
  | zero => simp [firstRefusedPart] at eq
  | succ n ih =>
    cases queue with
    | nil => simp [firstRefusedPart] at eq
    | cons x rest =>
      obtain ⟨v, q⟩ := x
      have here := reached v q List.mem_cons_self
      have later : ∀ w r, (w, r) ∈ rest → PlaceReach inv t s w r :=
        fun w r h => reached w r (List.mem_cons_of_mem _ h)
      simp only [firstRefusedPart] at eq
      split at eq
      · split at eq
        · exact ih later eq
        · refine ih (fun w r h => ?_) eq
          rcases List.mem_append.mp h with part | h
          · exact trans here (.step _ _ _ _ _ _ part (.refl _ _))
          · exact later w r h
      · rename_i no
        cases eq
        exact ⟨here, by simpa using no⟩

private theorem fault : PlaceFaultReached := by
  intro inv t u s p decls ok eq
  unfold misplacedAt misplacedIn at eq
  obtain ⟨⟨v, q⟩, summary, same⟩ := Option.map_eq_some_iff.mp eq
  cases walk : firstRefusedPart inv (2 ^ 24) [(t, s)] [] with
  | none =>
    rw [walk, Option.getD_none] at same
    cases same
    exact summary_fault decls ok summary
  | some found =>
    rw [walk, Option.getD_some] at same
    subst same
    refine walk_fault (fun v q h => ?_) walk
    cases List.mem_singleton.mp h
    exact .refl _ _

/-! ## At a fixed point an accepted type admits each reachable place -/

/-- A summary with no refusal whose demands meet a given condition. -/
private def Clear (P : Nat → ValuePlace → Prop) (a : PlaceSum) : Prop :=
  a.refused = none ∧ ∀ j p, code j p ∈ a.needs → P j p

variable {P : Nat → ValuePlace → Prop}

private theorem clear_join : Clear P (a.join b) ↔ Clear P a ∧ Clear P b := by
  have eq : (a.join b).refused = none ↔ a.refused = none ∧ b.refused = none := by
    cases h : a.refused <;> simp [PlaceSum.join, h]
  simp only [Clear, eq, show (a.join b).needs = unionSorted a.needs b.needs from rfl, mem_union]
  constructor
  · rintro ⟨⟨ha, hb⟩, needs⟩
    exact ⟨⟨ha, fun j p h => needs j p (.inl h)⟩, ⟨hb, fun j p h => needs j p (.inr h)⟩⟩
  · rintro ⟨⟨ha, na⟩, ⟨hb, nb⟩⟩
    exact ⟨⟨ha, hb⟩, fun j p h => h.elim (na j p) (nb j p)⟩

private theorem clear_combine {α : Type} {f : α → PlaceSum} {xs : List α}
    (h : Clear P (combine f a xs)) : Clear P a ∧ ∀ x ∈ xs, Clear P (f x) := by
  unfold combine at h
  induction xs generalizing a with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    obtain ⟨both, rest⟩ := ih h
    obtain ⟨start, head⟩ := clear_join.mp both
    refine ⟨start, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact head
    · exact rest y mem

private theorem own_clear (h : (ownPlaceSum inv t s).refused = none) :
    (rowOf inv t).placement.admits s = true := by
  unfold ownPlaceSum at h
  split at h
  · assumption
  · contradiction

private theorem named_clear (decls : Declarations inv) (table : TableSound inv S)
    (ok : Applied inv (.named id ts cs fs)) (clear : Clear P (atSite inv S (.named id ts cs fs) s)) :
    (rowOf inv (.named id ts cs fs)).placement.admits s = true ∧
    (S.get (id, capOf cs)).refused = none ∧
    ∀ j p, code j p ∈ (S.get (id, capOf cs)).needs →
      j < ts.length ∧ Clear P (atSite inv S (ts.getD j (.param j)) p) := by
  rw [named, clear_join] at clear
  obtain ⟨start, rest⟩ := clear_combine clear.2
  refine ⟨own_clear clear.1.1, ?_, ?_⟩
  · have eq := start.1
    simpa [specialize] using eq
  · intro j p hn
    obtain ⟨i, q, eq, lt, _⟩ := demand decls table ok s hn
    obtain ⟨rfl, rfl⟩ := unique_code eq
    have h := rest _ hn
    rw [arg_at S _ _ lt] at h
    exact ⟨lt, h⟩

/-- A direct query or a specialization of a query whose demanded
arguments themselves have evidence. An unchanged type is kept as is:
even an empty const substitution can fold a written operation. -/
private inductive Good (inv : Inventory) (S : PlaceTable) : Ty → ValuePlace → Prop where
  | direct {t : Ty} {s : ValuePlace} (ok : Applied inv t)
      (pass : (atSite inv S t s).refused = none) : Good inv S t s
  | inst {t : Ty} {s : ValuePlace} (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (ok : Applied inv t)
      (pass : (atSite inv S t s).refused = none)
      (args : ∀ j p, code j p ∈ (atSite inv S t s).needs → Good inv S (σ.getD j (.param j)) p) :
      Good inv S (t.subst σ ρ φ) s

private def Children (inv : Inventory) (S : PlaceTable) (t : Ty) : Prop :=
  ∀ u p, (u, p) ∈ placeStepTys inv t → Good inv S u p

/-- Stability sends a key's demands down to all the children of its
generic instance. Specialize those children with the actual arguments. -/
private theorem children (decls : Declarations inv) (fixed : placeRound inv S = S)
    {k : Key} (hk : k ∈ keys inv) (ok : ArgumentType inv ctx nc (keyTy inv k))
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) (pass : (S.get k).refused = none)
    (args : ∀ j p, code j p ∈ (S.get k).needs → Good inv S (σ.getD j (.param j)) p) :
    Children inv S ((keyTy inv k).subst σ ρ φ) := by
  have eq := round_get S hk
  rw [fixed, pass] at eq
  have clear : Clear (fun j p => Good inv S (σ.getD j (.param j)) p) (found inv S k) := by
    change S.get k = found inv S k at eq
    rw [← eq]
    exact ⟨pass, args⟩
  intro u p mem
  have step : placeStepTys inv ((keyTy inv k).subst σ ρ φ) =
      (placeStepTys inv (keyTy inv k)).map (fun x => (x.1.subst σ ρ φ, x.2)) :=
    steps decls ok.1 σ ρ φ
  rw [step] at mem
  obtain ⟨⟨v, q⟩, edge, same⟩ := List.mem_map.mp mem
  cases same
  have h := (clear_combine clear).2 (v, q) edge
  exact .inst σ ρ φ (Scope.part decls ok edge).1 h.1 h.2

private theorem direct_named (decls : Declarations inv) (table : TableSound inv S)
    (fixed : placeRound inv S = S) (ok : Applied inv (.named id ts cs fs))
    (pass : (atSite inv S (.named id ts cs fs) s).refused = none) :
    (rowOf inv (.named id ts cs fs)).placement.admits s = true ∧
      Children inv S (.named id ts cs fs) := by
  obtain ⟨own, key, args⟩ := named_clear (P := fun _ _ => True) decls table ok
    (s := s) ⟨pass, by simp⟩
  refine ⟨own, ?_⟩
  rw [← key_subst ok ts rfl]
  apply children decls fixed (key_mem ok) (key_domain ok) ts cs fs key
  intro j p mem
  obtain ⟨lt, h⟩ := args j p mem
  exact .direct ((applied_named.mp ok).2.1 _ (getD_mem lt (.param j))) h.1

private theorem inst_named (decls : Declarations inv) (table : TableSound inv S)
    (fixed : placeRound inv S = S) (σ : List Ty) (ρ : List CArg) (φ : List FnTy)
    (ok : Applied inv (.named id ts cs fs))
    (clear : Clear (fun j p => Good inv S (σ.getD j (.param j)) p)
      (atSite inv S (.named id ts cs fs) s)) :
    (rowOf inv ((Ty.named id ts cs fs).subst σ ρ φ)).placement.admits s = true ∧
      Children inv S ((Ty.named id ts cs fs).subst σ ρ φ) := by
  obtain ⟨own, key, args⟩ := named_clear decls table ok clear
  rw [cellsCommuteWithSubstitution inv (.named id ts cs fs) σ ρ φ (by simp)]
  refine ⟨own, ?_⟩
  have scope : Scoped ts.length cs.length (keyTy inv (id, capOf cs)) := by
    simpa only [List.length_replicate] using (key_domain ok).2
  rw [← key_subst ok ts rfl, subst_comp σ ρ φ scope (key_fns ok)]
  apply children decls fixed (key_mem ok) (key_domain ok) _ _ _ key
  intro j p mem
  obtain ⟨lt, h⟩ := args j p mem
  have arg := (applied_named.mp ok).2.1 _ (getD_mem lt (.param j))
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
    Option.map_some, Option.getD_some] using
    (Good.inst σ ρ φ arg h.1 h.2 : Good inv S ((ts.getD j (.param j)).subst σ ρ φ) p)

private theorem preserved (decls : Declarations inv) (table : TableSound inv S)
    (fixed : placeRound inv S = S) (g : Good inv S t s) :
    (rowOf inv t).placement.admits s = true ∧ Children inv S t := by
  induction g with
  | @direct t s ok pass =>
    cases t with
    | named => exact direct_named decls table fixed ok pass
    | param => exact ⟨rfl, by intro _ _ h; cases h⟩
    | _ =>
      rw [atSite, placeSums, at_index] at pass
      exact ⟨own_clear pass, by intro _ _ h; cases h⟩
  | @inst t s σ ρ φ ok pass args ih =>
    cases t with
    | named => exact inst_named decls table fixed σ ρ φ ok ⟨pass, args⟩
    | param j =>
      exact ih j s (by rw [param]; exact List.mem_cons_self)
    | _ =>
      rw [cellsCommuteWithSubstitution]
      · rw [atSite, placeSums, at_index] at pass
        exact ⟨own_clear pass, by intro _ _ h; cases h⟩
      · simp

private theorem holds (decls : Declarations inv) (table : TableSound inv S)
    (fixed : placeRound inv S = S) (g : Good inv S t s) : PlacementHolds inv t s := by
  intro u p path
  induction path with
  | refl => exact (preserved decls table fixed g).1
  | step _ _ _ _ _ _ mem _ ih => exact ih ((preserved decls table fixed g).2 _ _ mem)

private theorem decides (growth : SummaryFixedPoint) : PlacementDecides := by
  intro inv decls
  have fixed : placeRound inv (placeSummaries inv) = placeSummaries inv :=
    (growth.1 _ _ _ _ (growth.2 inv decls).2).1
  refine ⟨fixed, ?_⟩
  intro t s ok
  constructor
  · intro pass
    exact holds decls (summaries_sound decls) fixed (.direct ok (Option.isNone_iff_eq_none.mp pass))
  · intro h
    unfold decidePlacement
    cases e : (placeSumAt inv t s).refused with
    | none => rfl
    | some pair =>
      obtain ⟨u, p⟩ := pair
      obtain ⟨r, no⟩ := summary_fault decls ok e
      rw [h u p r] at no
      contradiction

end Kernel.L3.Placement

namespace Kernel

theorem placementHoldsInInstances : PlacementHoldsInInstances := L3.Placement.instances

theorem placeFaultReached : PlaceFaultReached := L3.Placement.fault

theorem placementDecides_of : SummaryFixedPoint → PlacementDecides := L3.Placement.decides

end Kernel
