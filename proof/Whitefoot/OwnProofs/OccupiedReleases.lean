import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.RowSteps

/-!
# Part L4, block G, part 6. Values before pending releases [STOR-3]

`OccupiedReleases` follows the row's ordered accesses and the field
moves in `EdgeInputs` for each origin identified by `releaseAt_running`.
It supplies the second premise of `releaseFixedPerEdge_of_parts`.
-/

namespace Kernel
namespace Occupancy

variable {P Ty : Type}

/-! ## What the ordered accesses establish about the final store -/

/-- A whole write fills the binding. Only a whole consumption empties it. -/
private def advance (act : ActId) (live : String → Prop) (a : Access) (x : String) : Prop :=
  (a.kind = .write ∧ a.place = Place.binding act x) ∨
  (live x ∧ (a.kind = .consume → a.place ≠ Place.binding act x))

private def present (act : ActId) (s : Store) (x : String) : Prop :=
  s.holds (Place.binding act x) = true

private theorem put_root {s t : Store} {p : Place} {v : Option Held} (h : s.put p v = some t) :
    ∃ w, t = s.setRoot p.root w ∧ (p.path = [] → w = v) ∧ (p.path ≠ [] → w.isSome = true) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil => exact ⟨v, (Option.some.inj h).symm, fun _ => rfl, fun hn => (hn rfl).elim⟩
  | cons i path =>
    simp only [Store.put] at h
    split at h <;> try contradiction
    all_goals
      obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨some (.owned w), rfl, by simp, fun _ => rfl⟩

section
variable {r : StrandReach} {s t : Store} {a : Access} {row next : Row P} {added : List RowEvent}

private theorem effect (h : RowAdvance r row s a added next t) :
    (t = s ∧ (a.kind = .write → ∃ v, s.get? a.place = some v)) ∨
    ∃ v, s.put a.place v = some t ∧ (v = none → a.kind = .consume) := by
  cases h with
  | read ha _ _ => exact .inl ⟨rfl, by simp [ha]⟩
  | consume ha _ _ hp => exact .inr ⟨none, hp, by simp [ha]⟩
  | write _ _ hp => exact .inr ⟨_, hp, by simp⟩
  | claim _ _ hg _ hp =>
    split at hp
    · exact .inl ⟨(Option.some.inj hp).symm, fun _ => ⟨_, hg⟩⟩
    · exact .inr ⟨_, hp, by simp⟩

private theorem advance_present (act : ActId) (h : RowAdvance r row s a added next t)
    {live : String → Prop} (hl : ∀ x, live x → present act s x) :
    ∀ x, advance act live a x → present act t x := by
  intro x hx
  rcases effect h with ⟨rfl, hg⟩ | ⟨v, hp, hv⟩
  · rcases hx with ⟨hw, he⟩ | ⟨hold, _⟩
    · obtain ⟨w, hw'⟩ := hg hw
      rw [he] at hw'
      simp [present, Store.holds, hw']
    · exact hl x hold
  obtain ⟨w, rfl, whole, part⟩ := put_root hp
  change ((s.setRoot a.place.root w).root? (.binding act x)).isSome = true
  by_cases he : Root.binding act x = a.place.root
  · rw [he, Store.root?_setRoot_self]
    by_cases he' : a.place.path = []
    · have eq : a.place = Place.binding act x := by
        rw [Place.binding, he, ← he']
      rw [whole he']
      cases ev : v with
      | some => rfl
      | none =>
        have hc := hv ev
        rcases hx with ⟨hw, _⟩ | ⟨_, hn⟩
        · simp [hw] at hc
        · exact (hn hc eq).elim
    · exact part he'
  · rw [Store.root?_setRoot_other _ _ he]
    rcases hx with ⟨_, hw⟩ | ⟨hold, _⟩
    · exact (he (by rw [hw]; rfl)).elim
    · exact hl x hold

private theorem unchanged (h : RowAdvance r row s a added next t) {root : Root}
    (hq : (!a.writes || a.place.root != root) = true) : t.root? root = s.root? root := by
  by_cases hn : root = a.place.root
  · have hr : a.kind = .read := by simpa [Access.writes, hn] using hq
    cases h <;> subst a <;> first | rfl | contradiction
  · rcases effect h with ⟨rfl, _⟩ | ⟨_, hp, _⟩
    · rfl
    obtain ⟨w, rfl, _⟩ := put_root hp
    exact Store.root?_setRoot_other _ _ hn

/-- Truncating one instruction later executes precisely the same instruction,
including the claim that records an access without changing the store. -/
private theorem before_step (point : P) (n : Nat) (acc : List RowEvent)
    (h : RowAdvance r row s a added next t) :
    execRow r (Row.beforeAccess point (n + 1) row) s acc =
      execRow r (Row.beforeAccess point n next) t (acc ++ added) := by
  cases h with
  | read ha hd hg => subst a; simp only [Row.beforeAccess, execRow, hd, hg]
  | consume ha hd hg hp => subst a; simp only [Row.beforeAccess, execRow, hd, hg, hp]
  | write ha hd hp => subst a; simp only [Row.beforeAccess, execRow, hd, hp]
  | claim ha hd hg hu hp =>
    subst a
    rw [Row.beforeAccess, execRow]
    simp only [hd, hg, hu]
    split at hp
    · cases hp; rfl
    · rw [hp]

private theorem records (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp only [RowEvent.accesses, List.filterMap_append]

private theorem before_prefix {start : Row P} {initial : Store} {acc : List RowEvent}
    (point : P) (h : RowPrefix r start initial row s acc) (n : Nat) :
    execRow r (Row.beforeAccess point ((RowEvent.accesses acc).length + n) start) initial [] =
      execRow r (Row.beforeAccess point n row) s acc := by
  induction h generalizing n with
  | entry => simp [RowEvent.accesses]
  | step pre step ih =>
    simp only [records, step.one_access, List.length_append, List.length_singleton,
      Nat.add_assoc, Nat.add_comm 1 n]
    rw [ih, before_step point n _ step]

end

private theorem run_present {r : StrandReach} {start : Row P} {initial final : Store}
    {events : List RowEvent} {ctl : Control P} (act : ActId)
    (run : execRow r start initial [] = .ok final events ctl) :
    ∀ x, (RowEvent.accesses events).foldl (advance act) (present act initial) x → present act final x := by
  apply execRow_induction r start initial final events ctl run
    (fun s acc => ∀ x, (RowEvent.accesses acc).foldl (advance act) (present act initial) x → present act s x)
  · exact fun _ h => h
  intro row s acc a added next t _ h _ ih
  rw [records, h.one_access, List.foldl_append]
  exact advance_present act h ih

private def quiet (a : Access) (b : Access) := !b.writes || b.place.root != a.place.root

/-- If nothing writes the root after a consumption, the store left by
that consumption and the final store agree there. -/
private theorem last_take {r : StrandReach} {start : Row P} {initial final : Store}
    {events : List RowEvent} {ctl : Control P} (point : P)
    (run : execRow r start initial [] = .ok final events ctl) :
    ∀ k a, (RowEvent.accesses events)[k]? = some a → a.kind = .consume →
      ((RowEvent.accesses events).drop (k + 1)).all (quiet a) = true →
      ∃ before ev c after, execRow r (Row.beforeAccess point k start) initial [] = .ok before ev c ∧
        before.put a.place none = some after ∧ final.root? a.place.root = after.root? a.place.root := by
  apply execRow_induction r start initial final events ctl run
    (fun s acc => ∀ k a, (RowEvent.accesses acc)[k]? = some a → a.kind = .consume →
      ((RowEvent.accesses acc).drop (k + 1)).all (quiet a) = true →
      ∃ before ev c after, execRow r (Row.beforeAccess point k start) initial [] = .ok before ev c ∧
        before.put a.place none = some after ∧ s.root? a.place.root = after.root? a.place.root)
  · simp [RowEvent.accesses]
  intro row s acc a added next t pre step _ ih k z hk hz hq
  rw [records, step.one_access] at hk hq
  by_cases lt : k < (RowEvent.accesses acc).length
  · rw [List.getElem?_append_left lt] at hk
    rw [List.drop_append_of_le_length (by omega), List.all_append, List.all_cons] at hq
    obtain ⟨before, ev, c, after, he, hp, hr⟩ := ih k z hk hz (Bool.and_eq_true_iff.mp hq).1
    have last := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hq).2).1
    exact ⟨before, ev, c, after, he, hp, (unchanged step last).trans hr⟩
  · have hle := (List.getElem?_eq_some_iff.mp hk).choose
    simp only [List.length_append, List.length_singleton] at hle
    have he : k = (RowEvent.accesses acc).length := by omega
    subst k
    rw [List.getElem?_append_right (by omega), Nat.sub_self] at hk
    have haz : a = z := Option.some.inj hk
    subst z
    have hp : s.put a.place none = some t := by
      cases step <;> subst a <;> first | assumption | contradiction
    refine ⟨s, acc, .goto point, t, ?_, hp, rfl⟩
    simpa only [Nat.add_zero, Row.beforeAccess, execRow] using before_prefix point pre 0


/-! ## The fields left by a projected consumption -/

private theorem set_part {ps qs : Parts} {i : Nat} {w : Option Owned}
    (hs : ps.set? i w = some qs) :
    qs.get? i = some w ∧ ∀ j, j ≠ i → qs.get? j = ps.get? j := by
  induction i generalizing ps qs with
  | zero =>
    cases ps <;> cases w <;> simp [Parts.set?] at hs <;> subst qs
    all_goals
      refine ⟨rfl, fun j hj => ?_⟩
      cases j <;> first | rfl | contradiction
  | succ i ih =>
    cases ps <;> rw [Parts.set?] at hs <;> try contradiction
    all_goals
      obtain ⟨u, h, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨h₁, h₂⟩ := ih h
      refine ⟨h₁, fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact h₂ j (by omega)

private theorem set_path {heap tag ps i is v v'}
    (hv : Parts.get? ps i = some (some v))
    (hs : Owned.setAt (.agg heap tag ps) (i :: is) none = some v') :
    (∀ j, j ≠ i → v'.at? [j] = (ps.get? j).join) ∧
    (is ≠ [] → ∃ w, v.setAt is none = some w ∧ v'.at? [i] = some w) := by
  have read {qs : Parts} (j : Nat) :
      Owned.at? (.agg heap tag qs) [j] = (qs.get? j).join := by
    simp only [Owned.at?]
    cases qs.get? j with
    | none => rfl
    | some o => cases o <;> rfl
  cases is with
  | nil =>
    rw [Owned.setAt] at hs
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨fun j hj => by rw [read, (set_part hq).2 j hj], fun h => (h rfl).elim⟩
  | cons k ks =>
    rw [Owned.setAt, hv] at hs
    cases hw : v.setAt (k :: ks) none <;> simp only [hw] at hs <;> try contradiction
    obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ⟨fun j hj => by rw [read, (set_part hq).2 j hj],
      fun _ => ⟨_, hw, by rw [read, (set_part hq).1]; rfl⟩⟩

private theorem fitted_field {tc : TypeCells Ty} {n k i : Nat} {ts : List Ty} {ps : Parts} {t : Ty}
    (hf : partsFitF (fitsF tc n) [] k ts ps = true) (ht : ts[i]? = some t) :
    ∃ v, ps.get? i = some (some v) ∧ fitsF tc n t v [] = true := by
  induction i generalizing ts ps k with
  | zero =>
    cases ts <;> simp at ht
    subst t
    cases ps <;> simp [partsFitF, pathsUnder] at hf
    exact ⟨_, rfl, hf.1⟩
  | succ i ih =>
    cases ts <;> simp only [List.getElem?_nil, List.getElem?_cons_succ] at ht <;> try contradiction
    cases ps <;> simp [partsFitF, pathsUnder] at hf
    exact ih hf.2 ht

variable [DecidableEq Ty] {c : Ctx Ty} {act : ActId} {val : Valuation} {store : Store}

/-- Every concrete place selected by a listed static release is occupied. -/
private def Full (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId)
    (ls : List (Loc Ty × Ty)) : Prop :=
  ∀ l t, (l, t) ∈ ls → ∀ q, concretizesB c.tc val store act l q = true → store.holds q = true

private theorem empty : Full c val store act [] := by simp [Full]

private theorem combine {xs ys : List (Loc Ty × Ty)}
    (h : Full c val store act xs) (g : Full c val store act ys) : Full c val store act (xs ++ ys) := by
  intro l t hm
  exact (List.mem_append.mp hm).elim (h l t) (g l t)

private theorem binding_eq {x : String} {q : Place} {tc : TypeCells Ty}
    (h : concretizesB tc val store act (bindingLoc x) q = true) :
    q = Place.binding act x := by
  simpa [concretizesB, bindingLoc, concretize, rootSel, Sel.places] using h

private theorem whole {x : String} {t : Ty} (h : present act store x) :
    Full c val store act [(bindingLoc x, t)] := by
  intro l u hm q hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
  rw [binding_eq hq]
  exact h

private def othersAt (x : String) (pre : List (StepR Ty)) (fields : List Ty)
    (step : Nat → StepR Ty) (i : Nat) : List (Loc Ty × Ty) :=
  (List.range fields.length).filterMap fun j =>
    if j == i then none else (fields[j]?).map fun w =>
      (.path ⟨.binding x, pre ++ [step j]⟩, w)

omit [DecidableEq Ty] in
/-- Both kinds of field step choose the list of fields of the actual value.
In particular a payload step has its tag, even for two equal payload types. -/
private theorem fields_at {t u : Ty} {heap tag ps} {n i : Nat} {s : StepR Ty}
    (hf : fitsF c.tc (n + 1) t (.agg heap tag ps) [] = true)
    (ht : fieldStepTyped c.tc t s = true) (hu : stepTy c.tc t s = some u)
    (hi : (match s with
      | .field j => i == j
      | .payload v j => i == j && v == tag
      | _ => false) = true) :
    ∃ fields : List Ty, ∃ step : Nat → StepR Ty,
      partsFitF (fitsF c.tc n) [] 0 fields ps = true ∧ fields[i]? = some u ∧
      s = step i ∧
      (∀ (q : Place) j, selStep c.tc val store (.one q) (step j) = some (.one (q.below [j]))) ∧
      ∀ x pre ss, siblingReleases.go c x t pre (s :: ss) =
        othersAt x pre fields step i ++ siblingReleases.go c x u (pre ++ [s]) ss := by
  have he : c.tc.elem t = none := Option.isNone_iff_eq_none.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1
  simp only [fitsF, he, show ([] : List Path).contains [] = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
  cases s <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hi
  case field j =>
    subst j
    have hvs : c.tc.variants t = [] := by
      simpa [fieldStepTyped] using (Bool.and_eq_true_iff.mp ht).2
    refine ⟨c.tc.fields t, StepR.field, ?_, hu, rfl, fun _ _ => rfl, ?_⟩
    · simpa only [hvs] using hf.2
    · intro x pre ss
      rw [siblingReleases.go, hu]
      rfl
  case payload v j =>
    obtain ⟨rfl, rfl⟩ := hi
    simp only [stepTy] at hu
    obtain ⟨fields, hv, hu⟩ := Option.bind_eq_some_iff.mp hu
    refine ⟨fields, StepR.payload _, ?_, hu, rfl, fun _ _ => rfl, ?_⟩
    · cases heq : c.tc.variants t with
      | nil => simp [heq] at hv
      | cons f fs =>
        rw [heq] at hv
        simpa only [heq, hv] using hf.2
    · intro x pre ss
      simp only [siblingReleases.go, stepTy, hv, Option.bind_some, hu, Option.getD_some]
      rfl

private theorem siblings_below {x : String} {pre ss : List (StepR Ty)} {q : Place}
    {n : Nat} {t : Ty} {v v' : Owned} {path : Path}
    (hpre : concretize c.tc val store act ⟨.binding x, pre⟩ = some (.one q))
    (hg : store.get? q = some (.owned v'))
    (hf : fitsF c.tc n t v [] = true)
    (hm : movePathMatches c.tc t v ss path = true)
    (hs : v.setAt path none = some v') :
    Full c val store act (siblingReleases.go c x t pre ss) := by
  induction ss generalizing pre q n t v v' path with
  | nil => exact empty
  | cons s ss ih =>
    cases path with
    | nil => simp [movePathMatches] at hm
    | cons i is =>
      cases v <;> try solve | cases is <;> simp [Owned.setAt] at hs
      rename_i heap tag ps
      cases n with
      | zero => simp [fitsF] at hf
      | succ n =>
        rw [movePathMatches] at hm
        obtain ⟨h, hm⟩ := Bool.and_eq_true_iff.mp hm
        obtain ⟨hi, ht⟩ := Bool.and_eq_true_iff.mp h
        cases hu : stepTy c.tc t s <;> rw [hu] at hm <;> try contradiction
        rename_i u
        have sel : (match s with
          | .field j => i == j
          | .payload v j => i == j && v == tag
          | _ => false) = true := by cases s <;> exact hi
        obtain ⟨fields, step, hfit, hty, hstep, hsel, hgo⟩ :=
          fields_at (val := val) (store := store) hf ht hu sel
        obtain ⟨w, hw, fw⟩ := fitted_field hfit hty
        obtain ⟨other, below⟩ := set_path hw hs
        have conc (j : Nat) :
            concretize c.tc val store act ⟨.binding x, pre ++ [step j]⟩ = some (.one (q.below [j])) := by
          rw [ov_conc_snoc, hpre, ov_step_some, hsel]
        rw [hgo]
        apply combine
        · intro l ty hl p hp
          obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hl
          split at hj
          · contradiction
          · rename_i ne
            obtain ⟨z, hz, eq⟩ := Option.map_eq_some_iff.mp hj
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
            obtain ⟨y, hy, _⟩ := fitted_field hfit hz
            have he : p = q.below [j] := by simpa [concretizesB, conc, Sel.places] using hp
            rw [he, Store.holds, ov_get_below hg, other j (by simpa using ne), hy]
            rfl
        · cases ss with
          | nil => exact empty
          | cons a rest =>
            have hn : is ≠ [] := by
              intro e
              subst is
              simp [Owned.at?, hw, movePathMatches] at hm
            obtain ⟨y, hy, hget⟩ := below hn
            apply ih (q := q.below [i]) (v := w) (v' := y) (path := is) (n := n)
            · rw [hstep]; exact conc i
            · rw [ov_get_below hg, hget]; rfl
            · exact fw
            · simpa only [Owned.at?, hw] using hm
            · exact hy


/-! ## Two projections of the ordered pairing in edgeMovesFit -/

private def consumes (acc : List Access) := acc.filter fun a => a.kind == .consume

/-- A pop takes a part. The other cases are checked against the operand's
own access, so no event proof needs the indices used to check field moves. -/
private inductive Takes : List (Option (RPlace Ty)) → List Access → Prop
  | nil : Takes [] []
  | cons {p : Option (RPlace Ty)} {ps} {a : Access} {as} (part : p = none → a.place.path ≠ [])
      (tail : Takes ps as) : Takes (p :: ps) (a :: as)

private theorem unindex (acc : List Access) (n : Nat) :
    ((acc.zipIdx n).filter fun z => z.1.kind == .consume).map Prod.fst = consumes acc := by
  induction acc generalizing n with
  | nil => rfl
  | cons a acc ih =>
    rw [List.zipIdx_cons, List.filter_cons]
    unfold consumes at *
    split <;> simp_all only [List.map_cons, List.filter_cons, ↓reduceIte]

private theorem ordered {xs : List (Option (RPlace Ty))} {ys : List (Access × Nat)}
    (hlen : xs.length = ys.length)
    (part : ∀ z ∈ xs.zip ys, z.1 = none → z.2.1.place.path ≠ []) :
    Takes xs (ys.map Prod.fst) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen; exact .nil
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons a as =>
      exact .cons (part (p, a) (by simp)) (ih (by simpa using hlen)
        (fun z h => part z (List.mem_cons_of_mem _ h)))

private theorem takes_of_fit {reach : StrandReach} {row : Row P} {point : P} {initial : Store}
    {es : List (Ev Ty)} {acc : List Access}
    (h : edgeMovesFit c.tc c.body act reach row point initial es acc = true) :
    Takes (es.flatMap Ev.edgeTakes) (consumes acc) := by
  unfold edgeMovesFit at h
  obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h
  rw [← unindex acc 0]
  apply ordered (beq_iff_eq.mp hl)
  rintro ⟨p, a, k⟩ hm e
  change p = none at e
  subst p
  have h := List.all_eq_true.mp hp _ hm
  change (!a.place.path.isEmpty) = true at h
  simpa using h

private theorem paired {α β : Type} {xs : List α} {ys : List β} {x : α}
    (hl : xs.length = ys.length) (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons z xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact ⟨y, by simp⟩
      obtain ⟨w, hw⟩ := ih (by simpa using hl) ht
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

private theorem indexed {acc : List Access} {n k : Nat} {a : Access}
    (h : (a, k) ∈ acc.zipIdx n) : n ≤ k ∧ acc[k - n]? = some a := by
  induction acc generalizing n with
  | nil => simp at h
  | cons z acc ih =>
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h; simp
    obtain ⟨le, he⟩ := ih h
    rw [show k - n = k - (n + 1) + 1 by omega, List.getElem?_cons_succ]
    exact ⟨by omega, he⟩

private theorem projected {x : String} {s : StepR Ty} {ss : List (StepR Ty)}
    {a : Access} {before after : Store} {later : List Access}
    (h : projectedMoveFits c.tc c.body act before ⟨.binding x, s :: ss⟩ a.place later = true)
    (hp : before.put a.place none = some after)
    (hr : store.root? a.place.root = after.root? a.place.root) :
    Full c val store act (siblingReleases c ⟨.binding x, s :: ss⟩) := by
  simp only [projectedMoveFits] at h
  split at h <;> try contradiction
  rename_i t v ht hv
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨he, hf⟩, hm⟩, _⟩ := h
  have hx : before.root? a.place.root = some (.owned v) := by rw [he, hv]
  have hs : ∃ v', v.setAt a.place.path none = some v' ∧
      store.root? (.binding act x) = some (.owned v') := by
    cases path : a.place.path with
    | nil => simp [path, movePathMatches] at hm
    | cons i is =>
      simp only [Store.put, path, hx] at hp
      obtain ⟨v', hu, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨v', hu, by rw [← he, hr, Store.root?_setRoot_self]⟩
  obtain ⟨v', hs, hg⟩ := hs
  unfold siblingReleases
  simp only [ownRoot]
  split
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ht]
    apply combine
    · exact siblings_below (pre := []) (q := Place.binding act x) rfl hg hf hm hs
    · apply whole
      change (store.root? (.binding act x)).isSome = true
      rw [hg]; rfl
  · exact empty

/-- This conclusion depends on membership of an operand alone. Ordering the
consumptions is needed here to recover the checked store at the move. -/
private theorem moved_parts {reach : StrandReach} {row : Row P} {point : P} {initial : Store}
    {es : List (Ev Ty)} {evs : List RowEvent} {ctl : Control P}
    (run : execRow reach row initial [] = .ok store evs ctl)
    (fit : edgeMovesFit c.tc c.body act reach row point initial es (RowEvent.accesses evs) = true)
    {p : RPlace Ty} (hm : some p ∈ es.flatMap Ev.edgeTakes) :
    Full c val store act (siblingReleases c p) := by
  unfold edgeMovesFit at fit
  obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp fit
  obtain ⟨⟨a, k⟩, hz⟩ := paired (beq_iff_eq.mp hl) hm
  have checked := List.all_eq_true.mp hp _ hz
  obtain ⟨hi, hc⟩ := List.mem_filter.mp (List.of_mem_zip hz).2
  have hk : (RowEvent.accesses evs)[k]? = some a := by simpa using (indexed hi).2
  obtain ⟨root, path⟩ := p
  cases root <;> try exact empty
  cases path with
  | nil => simp [siblingReleases, ownRoot, Full]
  | cons s ss =>
    rename_i x
    change (match execRow reach (Row.beforeAccess point k row) initial [] with
      | .ok before _ _ => projectedMoveFits c.tc c.body act before ⟨.binding x, s :: ss⟩ a.place
          ((RowEvent.accesses evs).drop (k + 1))
      | .stuck _ => false) = true at checked
    split at checked <;> try contradiction
    rename_i before ev ctl' he
    have hq : ((RowEvent.accesses evs).drop (k + 1)).all (quiet a) = true := by
      unfold projectedMoveFits at checked
      split at checked <;> try contradiction
      exact (Bool.and_eq_true_iff.mp checked).2
    obtain ⟨b, ev', c', after, hb, hu, hr⟩ := last_take point run k a hk (beq_iff_eq.mp hc) hq
    rw [he] at hb
    cases hb
    exact projected checked hu hr

end Occupancy
end Kernel
