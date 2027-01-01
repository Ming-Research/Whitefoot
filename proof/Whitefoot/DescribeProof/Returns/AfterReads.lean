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

/-- No index of a compared interval past what was removed was below the old length. -/
theorem removal_keeps {T : Type} {step : StepR T} {val : Valuation} {s t : Store}
    {w : Place} {n m : Nat} {i : Int}
    (old : wordAt s w Layout.len = some n) (now : wordAt t w Layout.len = some m)
    (shrinks : m ≤ n) (bound : step.pastRemoval val n = true)
    (position : match step with
      | .index _ x => i = (val x : Int)
      | .range _ lo hi => (val lo : Int) ≤ i ∧ i < (val hi : Int)
      | _ => False) :
    lengthAdmits (ownedAt s (w.below [Layout.len])) i =
      lengthAdmits (ownedAt t (w.below [Layout.len])) i := by
  have past : (n : Int) ≤ i := by
    cases step <;> simp [StepR.pastRemoval] at bound position <;> omega
  rw [admission_at_length old, admission_at_length now, decide_eq_false (by omega : ¬(0 ≤ i ∧ i < (n : Int))),
    decide_eq_false (by omega : ¬(0 ≤ i ∧ i < (m : Int)))]

/-- The two paths are compared in the running frame, each position of an interval
too, also one that was out of bounds at the call. The argument store need only
have the same length there. An unchanged length needs no comparison. -/
theorem position_kept {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s a b : Store} {act : ActId} {v : Bool} {x y : String} {xs ys rest : List (StepR T)}
    {step : StepR T} {t : T} {part : WinPart} {w : Place} {i : Int} {n m head cap : Nat}
    (cx : o.CoverAt self v x (xs ++ step :: rest))
    (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y)
    (left : (⟨.refParam x, xs⟩ : RPlace T).WalksTo o.tc val s act true (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).WalksTo o.tc val s act true (.one w))
    (desc : descriptor s w = some (n, head, cap))
    (old : wordAt a w Layout.len = some n) (now : wordAt b w Layout.len = some m)
    (windows : RowWindowsApartOn self o val s act)
    (grow : n < m → part = .next ∨ part = .free) (shrink : m < n → part.holdsLast = true)
    (position : match step with
      | .index _ x => i = (val x : Int)
      | .range _ lo hi => (val lo : Int) ≤ i ∧ i < (val hi : Int)
      | _ => False) :
    lengthAdmits (ownedAt a (w.below [Layout.len])) i =
      lengthAdmits (ownedAt b (w.below [Layout.len])) i := by
  have bound := windows v x y xs ys step rest t part w n head cap cx cy ne left right desc
  rcases Nat.lt_trichotomy n m with up | eq | down
  · exact growth_keeps old now (Nat.le_of_lt up) (bound.1 (grow up)) position
  · rw [admission_at_length old, admission_at_length now, eq]
  · exact removal_keeps old now (Nat.le_of_lt down) (bound.2 (shrink down)) position

/-- Compare the offset of an actual lookup with a change at the same
window. The base type rules out a segment lookup on this window. -/
theorem lookup_kept {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {self : Boundary T K} {o : OverlapAt T} {val : Valuation}
    {s a b : Store} {act : ActId} {v : Bool} {x y : String} {xs ys rest : List (StepR T)}
    {t : T} {r : StepR T} {part : WinPart} {w : Place} {i : Int} {n m head cap : Nat}
    (cx : o.CoverAt self v x (xs ++ r :: rest))
    (cy : o.CoverAt self true y (ys ++ [.part t part]))
    (ne : x ≠ y)
    (left : (⟨.refParam x, xs⟩ : RPlace T).WalksTo o.tc val s act true (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).WalksTo o.tc val s act true (.one w))
    (pos : PlacesSeen.LookupPosition o.tc val r i) (base : r.baseTy? = some t)
    (storage : o.tc.segmented t = false)
    (desc : descriptor s w = some (n, head, cap))
    (old : wordAt a w Layout.len = some n) (now : wordAt b w Layout.len = some m)
    (windows : RowWindowsApartOn self o val s act)
    (grow : n < m → part = .next ∨ part = .free) (shrink : m < n → part.holdsLast = true) :
    lengthAdmits (ownedAt a (w.below [Layout.len])) i =
      lengthAdmits (ownedAt b (w.below [Layout.len])) i := by
  cases r with
  | index b j =>
    change ∀ k : Nat, i = k → val j = k at pos
    by_cases negative : i < 0
    · rw [admission_at_length old, admission_at_length now]
      have no : ¬ 0 ≤ i := by omega
      simp [no]
    have eq : i = (val j : Int) := by
      have natural : i = (i.toNat : Int) := by omega
      exact natural.trans (congrArg Int.ofNat (pos i.toNat natural).symm)
    exact position_kept cx cy ne left right desc old now windows grow shrink eq
  | range b lo hi =>
    obtain ⟨j, rfl, lower, upper⟩ := pos
    refine position_kept cx cy ne left right desc old now windows grow shrink ?_
    change (val lo : Int) ≤ (j : Int) ∧ (j : Int) < (val hi : Int)
    omega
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

/-- Check old lookups for the roots left alone and new lookups for roots
written through. Only the latter need a separate physical comparison. -/
theorem after_reads (laws : StateLaws σ) (cov : CoversUnder σ st a u)
    (rooted : st.formalsRooted = true) (same : a.sameBut b)
    (changed : Changed (Listed ws) a.store b.store)
    (first : ∀ w ∈ ws, PhysicalApart st a w.1 w.2)
    (crossing : ∀ r ver d c ty, (r, ver) ∈ st.roots → st.formal? r = some d →
      a.capture d = some c → st.tyOf ver = some ty →
      ∀ part ∈ observed st d (a.inputs d) a.entry ty
        (captureContents (if ws.any (fun w => w.1 == r) then b.store else a.store) c),
      ∀ z, placeOf c part.path = some z → ∀ i k, part.lookup = some (i, k) →
      ∀ w ∈ ws, w.1 ≠ r → w.2.covers z = true →
        LookupAgreement a.store b.store w.2 i)
    (separate : ∀ x ∈ ws, ∀ y ∈ ws, y.2.covers x.2 = true → y.1 = x.1)
    (written : ∀ r ver d c ty, (r, ver) ∈ st.roots →
      st.formal? r = some d → a.capture d = some c → st.tyOf ver = some ty →
      (∃ y ∈ ws, y.1 = r) →
      ∀ part ∈ observed st d (a.inputs d) a.entry ty (captureContents b.store c), ∀ z,
        placeOf c part.path = some z → part.lookup = none →
        (∃ y ∈ ws, y.1 = r ∧ y.2.covers z = true) ∨
        ∃ old ∈ observed st d (a.inputs d) a.entry ty (captureContents a.store c),
          placeOf c old.path = some z ∧ old.lookup = none ∧ old.prefixOnly = part.prefixOnly) :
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
    exact lookup_at_word changed hz hl fun w hw over =>
      crossing r ver d c ty mem hd cap ht part hp z hz i k hl w hw (fun eq => off w hw eq over) over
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
      · rcases written r ver d c ty mem hd cap ht mine part hp z hz hl with
          ⟨y, hy, root, over⟩ | ⟨old, seen, loc, plain, prefixEq⟩
        · exact apart_below_write separate hw hy (by rw [root]; exact ne) over
        · have before := (first w hw).formal mem ne hd cap ht old seen z loc plain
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
  exact (after_reads laws cov rooted same changed (by simp) (by simp) (by simp) (by simp)).2

end Kernel.DescribeProof.Returns
