module

public import Whitefoot.CallProof.RowWalks
public import Whitefoot.CallProof.RangeElements
public import Whitefoot.DescribeProof.Returns.Typed

/-!
# Transport the caller's physical comparisons to a candidate return
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites

/-- Use the window comparison at the earlier calling turn. No description
of the resumed machine is required. -/
theorem windows_at_call {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (windows : WindowComparisonsAtCalls) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events c) :
    letI := R.bodyTypes src
    ∀ fn i f, (w.realization src).site g.point = some (fn, i) → (R.functions src).fn? fn = some f →
      RowWindowsApartOn f.boundary ((w.realization src).states fn i)
        ((w.realization src).val made g) made.store g.readAct := by
  letI := R.bodyTypes src
  have past := soFar_before so row.before
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  exact fun fn i f => windows R w permits src env start received h free made earlier past s strand g fn i f
    ⟨newest_reached past.execution, live, row.running, pending, mode, rest, stack⟩

/-- Reading a length as a natural number truncates negative integers
to zero. Neither representation admits a nonnegative index in that case. -/
theorem admission_at_length {s : Store} {w : Place} {n : Nat}
    (word : wordAt s w Layout.len = some n) (i : Int) :
    lengthAdmits (ownedAt s (w.below [Layout.len])) i = decide (0 ≤ i ∧ i < (n : Int)) := by
  unfold wordAt at word
  unfold ownedAt
  cases h : s.get? (w.below [Layout.len]) with
  | none => rw [h] at word; cases word
  | some x =>
    rw [h] at word
    cases x with
    | owned a =>
      cases a <;> try cases word
      unfold lengthAdmits
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    | _ => cases word

/-- Each index of a compared interval satisfies the same bound as
a single index. An empty interval supplies no such index. -/
theorem growth_keeps {T : Type} {step : StepR T} {val : Valuation} {s t : Store}
    {w : Place} {n m : Nat} {i : Int}
    (old : wordAt s w Layout.len = some n) (now : wordAt t w Layout.len = some m)
    (grows : n ≤ m) (bound : step.beforeGrowth val n = true)
    (position : match step with
      | .index _ x => i = (val x : Int)
      | .range _ lo hi => (val lo : Int) ≤ i ∧ i < (val hi : Int)
      | _ => False) :
    lengthAdmits (ownedAt s (w.below [Layout.len])) i =
      lengthAdmits (ownedAt t (w.below [Layout.len])) i := by
  have inside : 0 ≤ i ∧ i < (n : Int) := by
    cases step <;> simp [StepR.beforeGrowth] at bound position <;> omega
  rw [admission_at_length old, admission_at_length now, decide_eq_true inside,
    decide_eq_true (by omega : 0 ≤ i ∧ i < (m : Int))]

/-- A standing strict descendant on the other path rules out a removal
even when the rest of that path does not stand. -/
theorem removed_prefix {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {ok : String → Prop} {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s : Store} {act : ActId} {v : Bool} {x y : String} {xs ys : List (StepR T)}
    {t : T} {part : WinPart} {w p : Place} {k : Nat}
    (apart : CoversApart ok self o val s act)
    (cx : o.CoverAt self v x xs) (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y) (kx : ok x) (ky : ok y) (last : part.holdsLast = true)
    (base : (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w))
    (plain : PlainSteps (xs.take k))
    (at_ : (⟨.refParam x, xs.take k⟩ : RPlace T).Stands o.tc val s act (.one p))
    (below : w.covers p = true) (strict : p ≠ w) : False := by
  have out := (apart.removed v true x y xs ys t part cx cy ne kx ky (by simp) last w base).1
    k (.one p) plain at_
  exact strict (out.1 below)

/-- A removal cannot take a live element observed through another
parameter. Build the standing prefix through the index, without
assuming that the rest of the observation succeeds. -/
theorem removal_excludes_index {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {ok : String → Prop} {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s : Store} {act : ActId} {v : Bool} {x y : String} {xs ys rest : List (StepR T)}
    {t baseTy : T} {part : WinPart} {w : Place} {i : Sym} {n head cap : Nat}
    (apart : CoversApart ok self o val s act)
    (cx : o.CoverAt self v x (xs ++ .index baseTy i :: rest))
    (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y) (kx : ok x) (ky : ok y) (last : part.holdsLast = true)
    (left : (⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val s act (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w))
    (plain : PlainSteps xs) (storage : o.tc.segmented baseTy = false)
    (desc : descriptor s w = some (n, head, cap)) (len : wordAt s w Layout.len = some n)
    (fit : n ≤ cap) : n ≤ val i := by
  apply Nat.le_of_not_gt
  intro inside
  let a := StepR.index baseTy i
  let path := Layout.slotPath ((o.tc.subscript baseTy).slot head cap (val i))
  have formed : formationStep o.tc val s (.one w) a = some (.one (w.below path)) := by
    simp [a, formationStep, Sel.stepBound, Sel.len?, len, inside, Sel.stepShaped, Sel.lenShaped,
      storage, desc, fit, selStep, slotPlaces, path]
  obtain ⟨nd, z, root, steps⟩ := CallProof.steps_of_stands left
  have tailStep : stepsFrom o.tc val s (.one w) [a] = some (.one (w.below path)) :=
    CallProof.cons_from formed rfl
  have no : StepR.deref ∉ xs ++ [a] := by simp [a, nd]
  have stands := CallProof.stands_of_steps (act := act) no root (CallProof.append_from steps tailStep)
  have cut : (xs ++ a :: rest).take (xs ++ [a]).length = xs ++ [a] := by
    rw [show xs ++ a :: rest = (xs ++ [a]) ++ rest by simp, List.take_left]
  refine removed_prefix (k := (xs ++ [a]).length) (p := w.below path) apart cx cy ne kx ky last right ?_ ?_ ?_ ?_
  · rw [cut]
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact plain b h
    · obtain rfl := List.mem_singleton.mp h
      rfl
  · rw [cut]
    exact stands
  · exact ov_covers_iff.mpr ⟨rfl, List.prefix_append _ _⟩
  · intro eq
    have size := congrArg (fun p : Place => p.path.length) eq
    simp [Place.below, path, Layout.slotPath] at size

/-- A terminal range can extend beyond the window. Its visible positions
are still compared with every slot a removing body could reach. -/
theorem removal_excludes_range {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {ok : String → Prop} {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s : Store} {act : ActId} {v : Bool} {x y : String} {xs ys : List (StepR T)}
    {t : T} {part : WinPart} {w : Place} {lo hi : Sym} {i n head cap : Nat}
    (apart : CoversApart ok self o val s act)
    (cx : o.CoverAt self v x (xs ++ [.range t lo hi]))
    (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y) (kx : ok x) (ky : ok y) (last : part.holdsLast = true)
    (left : (⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val s act (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w))
    (storage : o.tc.segmented t = false) (desc : descriptor s w = some (n, head, cap))
    (fit : n ≤ cap) (lower : val lo ≤ i) (upper : i < val hi) : n ≤ i := by
  apply Nat.le_of_not_gt
  intro inside
  let slots := slotPlaces (o.tc.subscript t) w head cap
  let clipped := Sel.elems (w.run.advance (val lo)) (slots (offsets (val lo) (min (val hi) n)))
  let filled := Sel.elems w.run (slots (offsets 0 n))
  have visible : (⟨.refParam x, xs ++ [.range t lo hi]⟩ : RPlace T).Present o.tc val s act clipped := by
    refine .inr ⟨xs, t, lo, hi, .one w, rfl, left, ?_⟩
    simp [Sel.rangeBelow, desc, storage, fit, clipped, slots]
  have formed : formationStep o.tc val s (.one w) (.part t .filled) = some filled := by
    simp [formationStep, Sel.stepBound, Sel.stepShaped, Sel.lenShaped, desc, fit, storage,
      selStep, partOffsets, filled, slots]
  obtain ⟨nd, z, root, steps⟩ := CallProof.steps_of_stands right
  have tailStep : stepsFrom o.tc val s (.one w) [.part t .filled] = some filled :=
    CallProof.cons_from formed rfl
  have no : StepR.deref ∉ ys ++ [.part t .filled] := by simp [nd]
  have stands := CallProof.stands_of_steps (act := act) no root (CallProof.append_from steps tailStep)
  have during : StepsReached (ys ++ [.part t part]) (ys ++ [.part t .filled]) := by
    right
    rw [CallProof.during_append (List.cons_ne_nil _ [])]
    cases part <;> first | rfl | cases last
  have sep := (apart.reached v true x y _ _ _ _ cx cy (.inl rfl) during ne kx ky
    (by simp) filled (.inl stands)).1 clipped visible
  let p := w.below (Layout.slotPath ((o.tc.subscript t).slot head cap i))
  have found (l h : Nat) (lo' : l ≤ i) (hi' : i < h) : p ∈ slots (offsets l h) :=
    List.mem_map.mpr ⟨i, mem_offsets.mpr ⟨lo', hi'⟩, rfl⟩
  have overlap := sep.beside.1 p (found (val lo) (min (val hi) n) lower (by omega)) p (found 0 n (Nat.zero_le _) inside)
  exact Bool.false_ne_true (overlap.symm.trans (meets (ov_covers_refl p) (ov_covers_refl p)))

open RegionReads in
/-- Every non-final step of an observed path traverses storage. The
suffix is typed from a single value even when the first step indexes a run. -/
private theorem lookup_tail {T : Type} {tc : TypeCells T} {u : T} {x : Sel}
    {a b : StepR T} {ts : List (StepR T)} (path : FromTyped tc u x (a :: b :: ts)) :
    a.isNamed = false ∧ (∀ t l h, a ≠ .range t l h) ∧ ∃ v y, FromTyped tc v y (b :: ts) := by
  cases x with
  | one p =>
    change PathTyped tc u (a :: b :: ts) at path
    cases path with
    | field _ _ _ _ tail | payload _ _ _ _ tail | index _ _ _ tail =>
      exact ⟨rfl, (fun _ _ _ eq => by cases eq), _, .one p, tail⟩
  | elems base es =>
    change RunTyped tc u (a :: b :: ts) at path
    cases path with
    | index tail => exact ⟨rfl, (fun _ _ _ eq => by cases eq), u, .one base.toPlace, tail⟩

/-- The prefix up to a lookup is plain, and a range lookup ends the
compared path. Neither fact needs a selected element at the offset. -/
theorem lookup_path {T : Type} {tc : TypeCells T} {u : T} {x : Sel}
    {xs rest : List (StepR T)} {r : StepR T}
    (path : RegionReads.FromTyped tc u x (xs ++ r :: rest)) :
    PlainSteps xs ∧ (∀ t l h, r = .range t l h → rest = []) := by
  induction xs generalizing x u with
  | nil =>
    refine ⟨by simp [PlainSteps], fun t l h eq => ?_⟩
    cases rest with
    | nil => rfl
    | cons b ts => exact absurd eq ((lookup_tail path).2.1 t l h)
  | cons a xs ih =>
    have more : ∃ b ts, xs ++ r :: rest = b :: ts := by
      cases xs <;> exact ⟨_, _, rfl⟩
    obtain ⟨b, ts, eq⟩ := more
    rw [List.cons_append, eq] at path
    obtain ⟨head, _, v, y, tail⟩ := lookup_tail path
    rw [← eq] at tail
    obtain ⟨plain, last⟩ := ih (x := y) (u := v) tail
    refine ⟨fun step member => ?_, last⟩
    rcases List.mem_cons.mp member with rfl | mem
    · exact head
    · exact plain step mem

/-- The two paths are compared in the running frame. The argument
store need only have the same length there. An unchanged length needs
neither direction of the window comparison. -/
theorem index_kept {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s a b : Store} {act : ActId} {v : Bool} {x y : String} {xs ys rest : List (StepR T)}
    {t baseTy : T} {part : WinPart} {w : Place} {i : Sym} {n m head cap : Nat}
    (cx : o.CoverAt self v x (xs ++ .index baseTy i :: rest))
    (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y)
    (left : (⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val s act (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w))
    (plain : PlainSteps xs) (storage : o.tc.segmented baseTy = false)
    (desc : descriptor s w = some (n, head, cap)) (len : wordAt s w Layout.len = some n)
    (fit : n ≤ cap) (old : wordAt a w Layout.len = some n) (now : wordAt b w Layout.len = some m)
    (grow : n < m → RowWindowsApartOn self o val s act ∧ (part = .next ∨ part = .free))
    (shrink : m < n → CoversApart (fun _ => True) self o val s act ∧ part.holdsLast = true) :
    lengthAdmits (ownedAt a (w.below [Layout.len])) (val i) =
      lengthAdmits (ownedAt b (w.below [Layout.len])) (val i) := by
  rcases Nat.lt_trichotomy n m with up | eq | down
  · obtain ⟨windows, growth⟩ := grow up
    have bound := windows v x y xs ys (.index baseTy i) rest t part w n head cap cx cy ne growth left right desc
    exact growth_keeps (step := .index baseTy i) (val := val) old now (Nat.le_of_lt up) bound rfl
  · rw [admission_at_length old, admission_at_length now, eq]
  · obtain ⟨apart, last⟩ := shrink down
    have out := removal_excludes_index (xs := xs) (ys := ys) (rest := rest) (baseTy := baseTy)
      (i := i) apart cx cy ne trivial trivial last left right plain storage desc len fit
    rw [admission_at_length old, admission_at_length now]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

/-- Compare each position in the original interval, including positions
that were out of bounds at the call. -/
theorem range_kept {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s a b : Store} {act : ActId} {v : Bool} {x y : String} {xs ys : List (StepR T)}
    {t : T} {part : WinPart} {w : Place} {lo hi : Sym} {i n m head cap : Nat}
    (cx : o.CoverAt self v x (xs ++ [.range t lo hi]))
    (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y)
    (left : (⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val s act (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w))
    (storage : o.tc.segmented t = false) (desc : descriptor s w = some (n, head, cap))
    (fit : n ≤ cap) (old : wordAt a w Layout.len = some n) (now : wordAt b w Layout.len = some m)
    (grow : n < m → RowWindowsApartOn self o val s act ∧ (part = .next ∨ part = .free))
    (shrink : m < n → CoversApart (fun _ => True) self o val s act ∧ part.holdsLast = true)
    (lower : val lo ≤ i) (upper : i < val hi) :
    lengthAdmits (ownedAt a (w.below [Layout.len])) i =
      lengthAdmits (ownedAt b (w.below [Layout.len])) i := by
  rcases Nat.lt_trichotomy n m with up | eq | down
  · obtain ⟨windows, growth⟩ := grow up
    have bound := windows v x y xs ys (.range t lo hi) [] t part w n head cap cx cy ne growth left right desc
    refine growth_keeps (step := .range t lo hi) (val := val) old now (Nat.le_of_lt up) bound ?_
    change (val lo : Int) ≤ (i : Int) ∧ (i : Int) < (val hi : Int)
    omega
  · rw [admission_at_length old, admission_at_length now, eq]
  · obtain ⟨apart, last⟩ := shrink down
    have out := removal_excludes_range (xs := xs) (ys := ys) (lo := lo) (hi := hi) apart cx cy
      ne trivial trivial last left right storage desc fit lower upper
    rw [admission_at_length old, admission_at_length now]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

/-- Compare the offset of an actual lookup with a change at the same
window. The base type rules out a segment lookup on this window. -/
theorem lookup_kept {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s a b : Store} {act : ActId} {v : Bool} {x y : String} {xs ys rest : List (StepR T)}
    {t u : T} {sel : Sel} {r : StepR T} {part : WinPart} {w : Place} {i : Int} {n m head cap : Nat}
    (cx : o.CoverAt self v x (xs ++ r :: rest))
    (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y)
    (left : (⟨.refParam x, xs⟩ : RPlace T).Stands o.tc val s act (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).Stands o.tc val s act (.one w))
    (path : RegionReads.FromTyped o.tc u sel (xs ++ r :: rest))
    (pos : PlacesSeen.LookupPosition o.tc val r i) (base : r.baseTy? = some t)
    (storage : o.tc.segmented t = false)
    (desc : descriptor s w = some (n, head, cap)) (len : wordAt s w Layout.len = some n)
    (fit : n ≤ cap) (old : wordAt a w Layout.len = some n) (now : wordAt b w Layout.len = some m)
    (grow : n < m → RowWindowsApartOn self o val s act ∧ (part = .next ∨ part = .free))
    (shrink : m < n → CoversApart (fun _ => True) self o val s act ∧ part.holdsLast = true) :
    lengthAdmits (ownedAt a (w.below [Layout.len])) i =
      lengthAdmits (ownedAt b (w.below [Layout.len])) i := by
  obtain ⟨plain, last⟩ := lookup_path path
  cases r with
  | index b j =>
    change some b = some t at base
    obtain rfl := Option.some.inj base
    change ∀ k : Nat, i = k → val j = k at pos
    by_cases negative : i < 0
    · rw [admission_at_length old, admission_at_length now]
      have no : ¬ 0 ≤ i := by omega
      simp [no]
    have eq : i = (val j : Int) := by
      have natural : i = (i.toNat : Int) := by omega
      exact natural.trans (congrArg Int.ofNat (pos i.toNat natural).symm)
    rw [eq]
    exact index_kept cx cy ne left right plain storage desc len fit old now grow shrink
  | range b lo hi =>
    change some b = some t at base
    obtain rfl := Option.some.inj base
    obtain rfl := last _ lo hi rfl
    obtain ⟨j, rfl, lower, upper⟩ := pos
    exact range_kept cx cy ne left right storage desc fit old now grow shrink lower upper
  | segment b j =>
    change some b = some t at base
    obtain rfl := Option.some.inj base
    obtain ⟨runs, _⟩ := pos
    exact False.elim (Bool.false_ne_true (storage.symm.trans runs))
  | _ => cases pos

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {u : SValuation}
  {ws : List (String × Place)}

/-- For an unwritten formal, the old observations suffice. At a lookup
only the admission of the frozen index matters, even if the length changed. -/
theorem unwritten_observed (laws : StateLaws σ) (cov : CoversUnder σ st a u)
    (rooted : st.formalsRooted = true) (changed : Changed (Listed ws) a.store b.store)
    (first : ∀ w ∈ ws, PhysicalApart st a w.1 w.2)
    {r ver : String} {d : FormalReads} {c : Held} {ty : σ.Ty}
    (mem : (r, ver) ∈ st.roots) (hd : st.formal? r = some d)
    (cap : a.capture d = some c) (ht : st.tyOf ver = some ty)
    (off : ∀ w ∈ ws, w.1 ≠ r)
    (checks : ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store c),
      ∀ z, placeOf c part.path = some z → part.lookup.isSome = true →
        partAlike (captureContents a.store c) (captureContents b.store c) part = true) :
    observed st d (a.inputs d) a.entry ty (captureContents b.store c) =
      observed st d (a.inputs d) a.entry ty (captureContents a.store c) := by
  obtain ⟨p, _, agree⟩ := cov.2.2.2.1 (r, ver) mem
  dsimp only at agree
  unfold RootAgreement at agree
  rw [hd] at agree
  dsimp only at agree
  obtain ⟨c₀, ty₀, F⟩ := Iterations.formalParts_of laws agree
  have et := Option.some.inj (ht.symm.trans F.verTy)
  subst ty₀
  have held := (formal_frame cov rooted mem hd F).1
  have ec := Option.some.inj (cap.symm.trans held)
  subst c₀
  unfold observed observedEach
  apply congrArg List.flatten
  dsimp only
  apply List.map_congr_left
  intro o ho
  refine region_alike laws F.held _ o (fun base es ks he => ?_) fun part hp z hz => ?_
  · subst he
    exact ⟨_, _, rfl, rfl, by
      show some (false, 0, (projectSlots a.store es).length) = some (false, 0, (projectSlots b.store es).length)
      rw [projectSlots_length, projectSlots_length], rfl, projectRange_count _ _⟩
  · have seen := mem_observed (st := st) (d := d) (entry := a.entry) (memo' := a.inputs d)
      (memo := a.inputs d) rfl ho hp
    cases hl : part.lookup with
    | none =>
      refine alike_kept changed hz hl ?_
      rintro q ⟨root, hq⟩
      exact (first (root, q) hq).formal mem (off _ hq) hd cap ht part seen z hz hl
    | some k => exact alike_of_partAlike (checks part seen z hz (by rw [hl]; rfl))

/-- What the length write must preserve at a lookup and any prefixes
between the write and that lookup. -/
def LookupAgreement (s t : Store) (q : Place) (i : Int) : Prop :=
  ∀ z, q.covers z = true →
    (ownedAt t z).map Owned.shape = (ownedAt s z).map Owned.shape ∧
    lengthAdmits (ownedAt s z) i = lengthAdmits (ownedAt t z) i

private theorem length_integer {s : Store} {w : Place} {n : Nat}
    (word : wordAt s w Layout.len = some n) :
    ∃ bits sign value, ownedAt s (w.below [Layout.len]) = some (.int bits sign value) := by
  unfold wordAt at word
  unfold ownedAt
  cases h : s.get? (w.below [Layout.len]) with
  | none => rw [h] at word; cases word
  | some held =>
    rw [h] at word
    cases held with
    | owned a =>
      cases a <;> try cases word
      exact ⟨_, _, _, rfl⟩
    | _ => cases word

/-- No path strictly below an integer holds a value. At the word itself
the shape is fixed and only admission can distinguish two lengths. -/
theorem length_agreement {s t : Store} {w : Place} {n m : Nat} {i : Int}
    (old : wordAt s w Layout.len = some n) (now : wordAt t w Layout.len = some m)
    (keep : lengthAdmits (ownedAt s (w.below [Layout.len])) i =
      lengthAdmits (ownedAt t (w.below [Layout.len])) i) :
    LookupAgreement s t (w.below [Layout.len]) i := by
  obtain ⟨_, _, _, before⟩ := length_integer old
  obtain ⟨_, _, _, after⟩ := length_integer now
  intro z cover
  obtain ⟨tail, eq⟩ := covers_split cover
  change z = (w.below [Layout.len]).below tail at eq
  rw [eq, PlacesAgree.owned_below before, PlacesAgree.owned_below after]
  cases tail with
  | nil =>
    rw [before, after] at keep
    exact ⟨rfl, keep⟩
  | cons => exact ⟨rfl, rfl⟩

/-- A lookup needs agreement along its prefixes, including at any
length word that a write covers. -/
theorem lookup_at_word {s t : Store} {c : Held} {part : ObservedPart} {z : Place} {i : Int} {k : Bool}
    (changed : Changed (Listed ws) s t) (hz : placeOf c part.path = some z)
    (hl : part.lookup = some (i, k))
    (crossing : ∀ w ∈ ws, w.2.covers z = true →
      LookupAgreement s t w.2 i) :
    partAlike (captureContents s c) (captureContents t c) part = true := by
  unfold partAlike
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun j _ => ?_, ?_⟩
  · apply beq_iff_eq.mpr
    cases hp : placeOf c (part.path.take j) with
    | none => exact shape_placeless s t hp
    | some p =>
      unfold Kernel.shapeAt
      rw [content_placeOf s hp, content_placeOf t hp]
      symm
      by_cases hit : ∃ w ∈ ws, w.2.covers p = true
      · obtain ⟨w, hw, above⟩ := hit
        have over := placeOf_mono hp hz (List.take_prefix j part.path)
        exact (crossing w hw (ov_covers_trans above over) p above).1
      apply changed.shape
      rintro q ⟨r, hw⟩
      exact Bool.eq_false_iff.mpr fun above => hit ⟨(r, q), hw, above⟩
  · rw [hl]
    apply beq_iff_eq.mpr
    rw [content_placeOf s hz, content_placeOf t hz]
    by_cases hit : ∃ w ∈ ws, w.2.covers z = true
    · obtain ⟨w, hw, over⟩ := hit
      exact (crossing w hw over z over).2
    exact (quiet_shape changed z fun w hw => Bool.eq_false_iff.mpr fun over => hit ⟨w, hw, over⟩).admits i

/-- Even a newly visible descendant of a listed write is disjoint from
every write through a different root. -/
theorem apart_below_write {w y : String × Place} {z : Place} {part : ObservedPart}
    (separate : ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1)
    (hw : w ∈ ws) (hy : y ∈ ws) (ne : w.1 ≠ y.1) (over : y.2.covers z = true) :
    PartApart w.2 z part := by
  have away : w.2.overlaps y.2 = false := by
    unfold Place.overlaps
    exact Bool.or_eq_false_iff.mpr
      ⟨Bool.eq_false_iff.mpr fun h => ne (separate y hy w hw h),
       Bool.eq_false_iff.mpr fun h => ne (separate w hw y hy h).symm⟩
  have off := ov_apart_of_covers away (ov_covers_refl w.2) over
  unfold PartApart
  split
  · exact (Bool.or_eq_false_iff.mp (show (w.2.covers z || z.covers w.2) = false from off)).1
  · exact off

/-- Compare admission at the original lookups, where the calling row supplies the paths. -/
def LookupCrossings (st : State σ) (a b : ArrivalAt σ) (ws : List (String × Place)) : Prop :=
  ∀ r ver d c ty, (r, ver) ∈ st.roots → st.formal? r = some d →
  a.capture d = some c → st.tyOf ver = some ty →
  ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store c),
  ∀ z, placeOf c part.path = some z → ∀ i k, part.lookup = some (i, k) →
  ∀ w ∈ ws, w.1 ≠ r → w.2.covers z = true →
    LookupAgreement a.store b.store w.2 i

/-- Recover the kind of read that matters to another writer. For a
lookup only the index is fixed. Admission is proved separately. -/
def EarlierRead (old part : ObservedPart) : Prop :=
  match part.lookup with
  | none => old.lookup = none ∧ old.prefixOnly = part.prefixOnly
  | some (i, _) => ∃ k, old.lookup = some (i, k)

/-- A partially updated capture can expose a read relevant to a
different writer. Only reads outside the root's own writes need an
earlier witness. -/
def WrittenObservations (st : State σ) (a b : ArrivalAt σ) (ws : List (String × Place)) : Prop :=
  ∀ r ver d c ty, (r, ver) ∈ st.roots →
  st.formal? r = some d → a.capture d = some c → st.tyOf ver = some ty →
  (∃ y ∈ ws, y.1 = r) → captureContents b.store c ≠ captureContents a.store c →
  ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents b.store c), ∀ z,
    placeOf c part.path = some z →
    (∀ y ∈ ws, y.1 = r → y.2.covers z ≠ true) →
    ∀ w ∈ ws, w.1 ≠ r →
    (if part.lookup.isSome then w.2.covers z = true else ¬ PartApart w.2 z part) →
    ∃ old ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store c),
      placeOf c old.path = some z ∧ EarlierRead old part

/-- In particular, replacing every selected place leaves no such
obligation, even for a range with no elements. -/
theorem written_of_whole
    (whole : ∀ r ver d c, (r, ver) ∈ st.roots → st.formal? r = some d → a.capture d = some c →
      (∃ y ∈ ws, y.1 = r) → ∀ p ∈ heldPlaces c, ∃ y ∈ ws, y.1 = r ∧ y.2.covers p = true) :
    WrittenObservations st a b ws := by
  intro r ver d c ty mem hd cap _ mine _ part _ z hz off
  obtain ⟨p, hp, over⟩ := FollowsProof.physical_held (part := part) ((physical_placeOf c part).trans hz)
  obtain ⟨y, hy, same, above⟩ := whole r ver d c mem hd cap mine p hp
  exact (off y hy same (ov_covers_trans above over)).elim

/-- A single writing root needs only the original lookup comparisons
against other roots, regardless of how many places it writes. -/
theorem written_of_one_root {root : String} (only : ∀ w ∈ ws, w.1 = root) :
    WrittenObservations st a b ws := by
  rintro r ver d c ty _ _ _ _ ⟨y, hy, eq⟩ _ part _ z _ _ w hw ne
  exact (ne ((only w hw).trans ((only y hy).symm.trans eq))).elim

/-- Check old lookups for the roots left alone and new lookups for roots
written through. Only the latter need a separate physical comparison. -/
theorem after_reads (laws : StateLaws σ) (cov : CoversUnder σ st a u)
    (rooted : st.formalsRooted = true) (same : a.sameBut b)
    (changed : Changed (Listed ws) a.store b.store)
    (first : ∀ w ∈ ws, PhysicalApart st a w.1 w.2)
    (crossing : LookupCrossings st a b ws)
    (separate : ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1)
    (written : WrittenObservations st a b ws) :
    (∀ w ∈ ws, PhysicalApart st b w.1 w.2) ∧ lookupsKept st a b ws = true := by
  have checks : ∀ r ver d c ty, (r, ver) ∈ st.roots → st.formal? r = some d →
      a.capture d = some c → st.tyOf ver = some ty →
      ∀ part ∈ observed st d (a.inputs d) a.entry ty
        (captureContents (if ws.any (fun w => w.1 == r) then b.store else a.store) c),
      ∀ z, placeOf c part.path = some z → part.lookup.isSome = true →
      (∀ w ∈ ws, w.1 = r → w.2.covers z ≠ true) →
      partAlike (captureContents a.store c) (captureContents b.store c) part = true := by
    intro r ver d c ty mem hd cap ht part hp z hz marked off
    obtain ⟨⟨i, k⟩, hl⟩ := Option.isSome_iff_exists.mp marked
    apply lookup_at_word changed hz hl
    intro w hw over
    have ne : w.1 ≠ r := fun eq => off w hw eq over
    have compare := crossing r ver d c ty mem hd cap ht
    split at hp
    · rename_i hit
      by_cases eq : captureContents b.store c = captureContents a.store c
      · rw [eq] at hp
        exact compare part hp z hz i k hl w hw ne over
      obtain ⟨y, hy, root⟩ := List.any_eq_true.mp hit
      obtain ⟨old, seen, loc, earlier⟩ := written r ver d c ty mem hd cap ht
        ⟨y, hy, beq_iff_eq.mp root⟩ eq part hp z hz off w hw ne (by simp [hl, over])
      unfold EarlierRead at earlier
      rw [hl] at earlier
      obtain ⟨bit, previous⟩ := earlier
      exact compare old seen z loc i bit previous w hw ne over
    · exact compare part hp z hz i k hl w hw ne over
  have stable (r ver d c ty) (mem : (r, ver) ∈ st.roots) (hd : st.formal? r = some d)
      (cap : a.capture d = some c) (ht : st.tyOf ver = some ty) (off : ∀ w ∈ ws, w.1 ≠ r) :=
    unwritten_observed (b := b) laws cov rooted changed first mem hd cap ht off (by
      have no : ws.any (fun w => w.1 == r) = false :=
        List.any_eq_false.mpr fun w hw eq => off w hw (beq_iff_eq.mp eq)
      have check := checks r ver d c ty mem hd cap ht
      rw [no, ite_eq_right Bool.false_ne_true] at check
      exact fun part hp z hz marked => check part hp z hz marked fun w hw eq => (off w hw eq).elim)
  constructor
  · intro w hw
    constructor
    · intro r ver p mem ne hd hp
      rw [same.2.1] at hp
      exact (first w hw).ordinary mem ne hd hp
    · intro r ver d c ty mem ne hd cap ht part hp z hz hl
      unfold ArrivalAt.capture at cap
      rw [same.1, same.2.1] at cap
      unfold ArrivalAt.inputs at hp
      rw [same.1, same.2.1] at hp
      by_cases mine : ∃ y ∈ ws, y.1 = r
      · by_cases hit : ∃ y ∈ ws, y.1 = r ∧ y.2.covers z = true
        · obtain ⟨y, hy, root, over⟩ := hit
          exact apart_below_write separate hw hy (by rw [root]; exact ne) over
        by_cases eq : captureContents b.store c = captureContents a.store c
        · rw [eq] at hp
          exact (first w hw).formal mem ne hd cap ht part hp z hz hl
        apply Classical.byContradiction
        intro conflict
        obtain ⟨old, seen, loc, earlier⟩ := written r ver d c ty mem hd cap ht mine eq part hp z hz
          (fun y hy root over => hit ⟨y, hy, root, over⟩) w hw ne (by simp [hl, conflict])
        unfold EarlierRead at earlier
        rw [hl] at earlier
        obtain ⟨plain, prefixEq⟩ := earlier
        have before := (first w hw).formal mem ne hd cap ht old seen z loc plain
        apply conflict
        unfold PartApart at before ⊢
        rw [prefixEq] at before
        exact before
      have eq := stable r ver d c ty mem hd cap ht fun y hy e => mine ⟨y, hy, e⟩
      refine (first w hw).formal mem ne hd cap ht part ?_ z hz hl
      rw [← eq]
      exact hp
  · unfold lookupsKept
    refine List.all_eq_true.mpr fun ⟨r, ver⟩ mem => ?_
    dsimp only
    cases hd : st.formal? r with
    | none => rfl
    | some d =>
      obtain ⟨p, _, agree⟩ := cov.2.2.2.1 (r, ver) mem
      dsimp only at agree
      unfold RootAgreement at agree
      rw [hd] at agree
      dsimp only at agree
      obtain ⟨c, ty, F⟩ := Iterations.formalParts_of laws agree
      have cap := (formal_frame cov rooted mem hd F).1
      rw [Option.all_some, cap, F.verTy]
      refine List.all_eq_true.mpr fun part hp => ?_
      cases hl : part.lookup with
      | none => rfl
      | some k =>
        rw [physical_placeOf]
        cases hz : placeOf c part.path with
        | none => rfl
        | some z =>
          rw [Option.all_some, Bool.or_eq_true]
          right
          rw [Bool.or_eq_true]
          by_cases hit : ∃ w ∈ ws, w.1 = r ∧ w.2.covers z = true
          · obtain ⟨w, hw, eq, over⟩ := hit
            exact .inl (List.any_eq_true.mpr ⟨w, hw, by rw [eq, beq_self_eq_true, Bool.true_and, over]⟩)
          refine .inr (checks r ver d c ty mem hd cap F.verTy part ?_ z hz (by rw [hl]; rfl)
            fun w hw eq over => hit ⟨w, hw, eq, over⟩)
          split
          · exact hp
          · rename_i no
            have off : ∀ w ∈ ws, w.1 ≠ r := fun w hw eq =>
              no (List.any_eq_true.mpr ⟨w, hw, beq_iff_eq.mpr eq⟩)
            rw [← stable r ver d c ty mem hd cap F.verTy off]
            exact hp

/-- With no reference writes the candidate store agrees everywhere.
The history and the continuation result need not be fixed. -/
theorem empty_lookups (laws : StateLaws σ) (cov : CoversUnder σ st a u)
    (rooted : st.formalsRooted = true) (same : a.sameBut b)
    (outside : ∀ p, b.store.get? p = a.store.get? p) :
    lookupsKept st a b [] = true := by
  have changed : Changed (Listed []) a.store b.store :=
    changed_at_return (fun p _ => outside p) (by simp)
  exact (after_reads laws cov rooted same changed (by simp) (by simp [LookupCrossings])
    (by simp) (by simp [WrittenObservations])).2

/-- Both a physical return and a restored transfer use the argument turn for
the initial comparison. No later turn or result is needed for an empty list. -/
theorem ArgumentsMade.apart_replayed {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (frames : FramesAgree) (reach : ParametersReachStorage) (covered : RunsCovered)
    (formed : AcceptedCodeFormed) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received c.made c.earlier)
    {v : SValuation} (given : c.args v) (cov : CoversUnder (R.setting src) c.state c.a1 v)
    {a2 : ArrivalAt (R.setting src)} {finish : Store} :
    let writes := callPlaces (R.setting src) c.state c.info v c.a1.store
    ReplayedWrites writes c.a1 a2 finish →
    (writes ≠ [] → LookupCrossings c.state c.a1 a2 writes) →
    (writes ≠ [] → WrittenObservations c.state c.a1 a2 writes) →
    (writes ≠ [] → (∀ x ∈ writes, ∀ y ∈ writes, y.2.covers x.2 = true → y.1 = x.1) →
      (∀ x ∈ writes, PhysicalApart c.state a2 x.1 x.2) → lookupsKept c.state c.a1 a2 writes = true →
      StoreTyped (R.setting src) c.state a2) →
    (∀ x ∈ writes, PlaceApart c.state a2 x.1 x.2 true) ∧ lookupsKept c.state c.a1 a2 writes = true := by
  intro writes replay crossing written typed
  have rooted := CallWriteApart.formed_roots (CallWriteApart.call_formed h.accepts h.reads c.at_.into c.at_.state).1
  by_cases empty : writes = []
  · rw [empty] at replay ⊢
    exact ⟨by simp, empty_lookups h.laws cov rooted replay.same (fun p => replay.outside p (by simp))⟩
  have before := CallWriteApart.apart_at_arguments h frames reach covered formed free so c.ready c.at_ given cov
  obtain ⟨outside, on, _, _, _, _, _, _, _, _, K⟩ :=
    CallWriteApart.facts_at_arguments h frames reach covered formed free so c.ready c.at_
  have separate := covering_root K outside c.at_.into c.at_.state on
    (fun r => .inl (congrFun c.at_.place r)) given cov rooted (fun z hz => (before z hz).1)
  obtain ⟨apart, lookups⟩ := after_reads h.laws cov rooted replay.same
    (changed_at_return replay.outside replay.around) (fun x hx => PhysicalApart.of_place (before x hx).2)
    (crossing empty) separate (written empty)
  have store := typed empty separate apart lookups
  exact ⟨fun x hx => (apart x hx).place store, lookups⟩

end Kernel.DescribeProof.Returns
