import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.RowPrefixWindows
import Whitefoot.OwnProofs.RowSteps

/-!
# Part L4, block G, part 6. Values before pending releases [STOR-3]

`occupiedReleases_of_framesAgree` starts from the live bindings in
`FramesAgree` and follows the row's ordered accesses and the field moves
in `EdgeInputs`. It establishes `OccupiedReleases` in the store returned
by the row, supplying the second premise of `releaseFixedPerEdge_of_parts`.
-/

namespace Kernel

variable {kw : ReadWidths}
namespace Occupancy

variable {P Ty : Type}

/-! ## What the ordered accesses establish about the final store -/

/-- A whole write fills the binding. Only a whole consumption empties it. -/
def advance (act : ActId) (live : String → Prop) (a : Access) (x : String) : Prop :=
  (a.kind = .write ∧ a.place = Place.binding act x) ∨
  (live x ∧ (a.kind = .consume → a.place ≠ Place.binding act x))

/-- Whether a binding's place holds a value. -/
def present (act : ActId) (s : Store) (x : String) : Prop :=
  s.holds (Place.binding act x) = true

/-- A write leaves its root holding a value, unless it empties the whole root. -/
theorem put_root {s t : Store} {p : Place} {v : Option Held} (h : s.put p v = some t) :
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

/-- A binding that holds a value holds one after any access but a consumption
of the whole binding. -/
theorem advance_present (act : ActId) (h : RowAdvance r row s a added next t)
    {live : String → Prop} (hl : ∀ x, live x → present act s x) :
    ∀ x, advance act live a x → present act t x := by
  intro x hx
  rcases h.storeEffect with ⟨rfl, hg⟩ | ⟨v, hp, _, hv⟩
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
  · rcases h.storeEffect with ⟨rfl, _⟩ | ⟨_, hp, _, _⟩
    · rfl
    obtain ⟨w, rfl, _⟩ := put_root hp
    exact Store.root?_setRoot_other _ _ hn

private theorem records (xs ys : List RowEvent) :
    RowEvent.accesses (xs ++ ys) = RowEvent.accesses xs ++ RowEvent.accesses ys := by
  simp only [RowEvent.accesses, List.filterMap_append]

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
    simpa only [Nat.add_zero, Row.beforeAccess, execRow] using pre.beforeAccess point 0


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
      fun _ => ⟨_, rfl, by rw [read, (set_part hq).1]; rfl⟩⟩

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

variable {c : Ctx Ty} {act : ActId} {val : Valuation} {store : Store}

/-- Every concrete place selected by a listed static release is occupied. -/
private def Full (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId)
    (ls : List (Loc Ty × Ty)) : Prop :=
  ∀ l t, (l, t) ∈ ls → ∀ q, concretizesB c.tc val store act l q = true → store.holds q = true

private theorem empty : Full c val store act [] := by simp [Full]

private theorem combine {xs ys : List (Loc Ty × Ty)}
    (h : Full c val store act xs) (g : Full c val store act ys) : Full c val store act (xs ++ ys) := by
  intro l t hm
  exact (List.mem_append.mp hm).elim (h l t) (g l t)

private theorem Full.insertAt {xs ys : List (Loc Ty × Ty)} {i : Nat}
    (h : Full c val store act (xs ++ ys)) :
    Full c val store act (xs.take i ++ ys ++ xs.drop i) := by
  intro l t hm
  exact h l t (List.mem_append.mpr (mem_sibling_walk.mp hm))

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

/-- Both kinds of field step choose the list of fields of the actual value.
In particular a payload step has its tag, even for two equal payload types. -/
private theorem fields_at {t u : Ty} {heap tag ps} {n i : Nat} {s : StepR Ty}
    (hf : fitsF c.tc (n + 1) t (.agg heap tag ps) [] = true)
    (ht : fieldStepTyped c.tc t s = true) (hu : stepTy c.tc t s = some u)
    (hi : (match (generalizing := false) s with
      | .field j => i == j
      | .payload v j => i == j && v == tag
      | _ => false) = true) :
    ∃ fields : List Ty, ∃ step : Nat → StepR Ty,
      partsFitF (fitsF c.tc n) [] 0 fields ps = true ∧ fields[i]? = some u ∧
      s = step i ∧
      (∀ (q : Place) j, selStep c.tc val store (.one q) (step j) = some (.one (q.below [j]))) ∧
      ∀ x pre ss, siblingReleases.go c x t pre (s :: ss) =
        (othersAt x pre fields step i).take i ++ siblingReleases.go c x u (pre ++ [s]) ss ++
          (othersAt x pre fields step i).drop i := by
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
    · have nonempty : (c.tc.fields t).isEmpty = false := by
        cases eq : c.tc.fields t with
        | nil => simp [stepTy, eq] at hu
        | cons => rfl
      simpa only [hvs, nonempty, Bool.false_eq_true, and_false, ↓reduceIte] using hf.2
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
        have shape := hf.2
        simp only [heq, hv, Bool.and_eq_true] at shape
        exact shape.2
    · intro x pre ss
      simp only [siblingReleases.go, stepTy, hv, Option.bind_some, hu, Option.getD_some]
      rfl

private theorem siblings_below [DecidableEq Ty] {x : String} {pre ss : List (StepR Ty)} {q : Place}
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
      case keyed => cases n <;> simp [fitsF] at hf
      rename_i heap tag ps
      cases n with
      | zero => simp [fitsF] at hf
      | succ n =>
        have parts : ((match (generalizing := false) s with
          | .field j => i == j
          | .payload v j => i == j && v == tag
          | _ => false) && fieldStepTyped c.tc t s &&
          (match stepTy c.tc t s, Owned.at? (.agg heap tag ps) [i] with
           | some u, some w => movePathMatches c.tc u w ss is
           | _, _ => false)) = true := by cases s <;> exact hm
        obtain ⟨h, restFit⟩ := Bool.and_eq_true_iff.mp parts
        obtain ⟨sel, ht⟩ := Bool.and_eq_true_iff.mp h
        cases hu : stepTy c.tc t s <;> rw [hu] at restFit <;> try contradiction
        rename_i u
        obtain ⟨fields, step, hfit, hty, hstep, hsel, hgo⟩ :=
          fields_at (val := val) (store := store) (i := i) hf ht hu sel
        obtain ⟨w, hw, fw⟩ := fitted_field hfit hty
        obtain ⟨other, below⟩ := set_path hw hs
        have conc (j : Nat) :
            concretize c.tc val store act ⟨.binding x, pre ++ [step j]⟩ = some (.one (q.below [j])) := by
          rw [ov_conc_snoc, hpre, ov_step_some, hsel]
        rw [hgo]
        apply Full.insertAt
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
              simp [Owned.at?, hw, movePathMatches] at restFit
            obtain ⟨y, hy, hget⟩ := below hn
            apply ih (q := q.below [i]) (v := w) (v' := y) (path := is) (n := n)
            · rw [hstep]; exact conc i
            · rw [ov_get_below hg, hget]; rfl
            · exact fw
            · simpa only [Owned.at?, hw] using restFit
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
    split <;> simp_all only [List.map_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte]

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

variable [DecidableEq Ty]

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
  by_cases own : (c.body.isOwn x && !(s :: ss).contains .deref) = true
  · simp only [ownRoot, own, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, ht]
    apply combine
    · exact siblings_below (pre := []) (q := Place.binding act x) rfl hg hf hm hs
    · apply whole
      change (store.root? (.binding act x)).isSome = true
      rw [hg]; rfl
  · simp only [ownRoot, own]
    exact empty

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
  | nil => unfold siblingReleases; split <;> exact empty
  | cons s ss =>
    rename_i x
    change (match execRow reach (Row.beforeAccess point k row) initial [] with
      | .ok before _ _ => projectedMoveFits c.tc c.body act before ⟨.binding x, s :: ss⟩ a.place
          ((RowEvent.accesses evs).drop (k + 1))
      | .stuck _ => false) = true at checked
    split at checked <;> try contradiction
    rename_i before ev ctl' he
    have hq : ((RowEvent.accesses evs).drop (k + 1)).all (quiet a) = true := by
      simp only [projectedMoveFits] at checked
      split at checked <;> try contradiction
      exact (Bool.and_eq_true_iff.mp checked).2
    obtain ⟨b, ev', c', after, hb, hu, hr⟩ := last_take point run k a hk (beq_iff_eq.mp hc) hq
    rw [he] at hb
    cases hb
    exact projected checked hu hr


/-! ## Live names in the analysis

Killing a name erases its first occurrence. `Joins.Good.liveNodup` gives
distinct names at node entry. Each event preserves this property. -/

open Joins

omit [DecidableEq Ty] in
private theorem bind_live (a : AState Ty) (x : String) (h : a.live.Nodup) :
    (a.bind x).live.Nodup ∧ ∀ y ∈ (a.bind x).live, y ∈ a.live ∨ y = x := by
  simp only [AState.bind]
  split
  · exact ⟨h, fun _ hy => .inl hy⟩
  · rename_i hn
    simp at hn
    exact ⟨by simp [List.nodup_append, h]; exact fun y hy he => hn (he ▸ hy), by simp⟩

private theorem write_live (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    (writeEffect c a p).live = a.live := by
  unfold writeEffect
  split
  · rfl
  exact fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)

private theorem window_live (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) (t : Ty)
    (keeps : Loc Ty → Loc Ty → Bool) : (endWindowRefs c a p t keeps).live = a.live := by
  unfold endWindowRefs
  exact fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)

private def Used (c : Ctx Ty) (xs : List String) (ls : List (Leaf Ty))
    (ys : List String) (rs : List OwnRejection) : Prop :=
  ys.Nodup ∧ ys ⊆ xs ∧ (rs = [] → ∀ p, .use p .move ∈ ls →
    consumeRejection c p = none ∧ ∀ x ∈ ys, ownRoot c p ≠ some x)

private theorem use_one (c : Ctx Ty) (a : AState Ty) (h : a.live.Nodup) (l : Leaf Ty) :
    Used c a.live [l] (useLeaf c a l).1.live (useLeaf c a l).2 := by
  cases l with
  | lit => simp [useLeaf, Used, h]
  | use p sp =>
    simp only [useLeaf]
    split
    · simp [Used, h]
    cases sp with
    | bare => simp [Used, h]
    | move =>
      cases hc : consumeRejection c p <;>
        cases countedRejection c c.counted ((Kernel.resolve a p).map Loc.root) <;>
        try solve | simp [Used, h]
      simp only [consumeEffect]
      split
      · rename_i x hx
        simp only [Used, AState.kill, AState.invalidate]
        refine ⟨List.Pairwise.sublist List.erase_sublist h, List.erase_subset, ?_⟩
        intro _ q hq
        have he : q = p := by simpa using hq
        subst q
        exact ⟨hc, fun y hy e => by
          rw [hx] at e
          cases e
          exact h.not_mem_erase hy⟩
      · rename_i hx
        have he : ((Kernel.resolve a p).foldl (fun s l =>
            s.invalidate c (.consume l) "a consumption of a prefix of its path") a).live = a.live :=
          fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)
        simp [Used, AState.recordWrite, he, h, hc, hx]

private theorem used_fold {α : Type} (c : Ctx Ty) (a : AState Ty) (ha : a.live.Nodup)
    (args : List α) (leaf : α → Option (Leaf Ty))
    (f : AState Ty × List OwnRejection → α → AState Ty × List OwnRejection)
    (one : ∀ s rs z, ∃ err, (f (s, rs) z).2 = rs ++ err ∧
      (s.live.Nodup → Used c s.live (leaf z).toList (f (s, rs) z).1.live err)) :
    Used c a.live (args.filterMap leaf) (args.foldl f (a, [])).1.live (args.foldl f (a, [])).2 := by
  rw [← List.reverse_reverse args]
  generalize args.reverse = rev
  induction rev with
  | nil => simp [Used, ha]
  | cons z rev ih =>
    rw [List.reverse_cons]
    generalize rev.reverse = args at ih ⊢
    rw [List.filterMap_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize args.foldl f (a, []) = pair at ih ⊢
    obtain ⟨s, rs⟩ := pair
    obtain ⟨err, he, tail⟩ := one s rs z
    obtain ⟨hn, sub, ok⟩ := tail ih.1
    refine ⟨hn, fun _ hx => ih.2.1 (sub hx), ?_⟩
    intro clean p hp
    rw [he, List.append_eq_nil_iff] at clean
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨hc, hl⟩ := ih.2.2 clean.1 p h
      exact ⟨hc, fun x hx => hl x (sub hx)⟩
    · apply ok clean.2 p
      cases h' : leaf z <;> simp [h'] at h ⊢ <;> assumption

private theorem uses (c : Ctx Ty) (a : AState Ty) (ha : a.live.Nodup) (ls : List (Leaf Ty)) :
    Used c a.live ls (useLeaves c a ls).1.live (useLeaves c a ls).2 := by
  unfold useLeaves
  have e : ls.filterMap some = ls := by simp
  simpa only [e] using used_fold c a ha ls some
    (fun (s, rs) l => ((useLeaf c s l).1, rs ++ (useLeaf c s l).2))
    (fun s _ l => ⟨_, rfl, fun h => use_one c s h l⟩)

/-- Names established by a whole write following the operands. -/
private def binds : Ev Ty → List String
  | .init x _ | .pop _ x | .share x .. | .close x _ => [x]
  | .assign p _ => p.wholeBinding.toList
  | .select _ _ bs _ | .destructure _ bs _ => bs.map Prod.fst
  | .call _ _ _ dests _ => dests
  | .joinOne x | .input x _ | .handle x _ => [x]
  | _ => []

private def LiveStep (c : Ctx Ty) (a : AState Ty) (e : Ev Ty)
    (ys : List String) (rs : List OwnRejection) : Prop :=
  ys.Nodup ∧ (rs = [] →
    (∀ p, .use p .move ∈ e.operands → consumeRejection c p = none) ∧
    ∀ x ∈ ys, x ∈ binds e ∨ (x ∈ a.live ∧
      ∀ p, .use p .move ∈ e.operands → ownRoot c p ≠ some x))

private theorem from_used {a : AState Ty} {e : Ev Ty} {ys : List String} {rs : List OwnRejection}
    (h : Used c a.live e.operands ys rs) {zs : List String} {errs : List OwnRejection}
    (hn : zs.Nodup) (sub : ∀ x ∈ zs, x ∈ ys ∨ x ∈ binds e)
    (clean : errs = [] → rs = []) : LiveStep c a e zs errs := by
  refine ⟨hn, fun he => ⟨fun p hp => (h.2.2 (clean he) p hp).1, ?_⟩⟩
  intro x hx
  rcases sub x hx with hy | hy
  · exact .inr ⟨h.2.1 hy, fun p hp => (h.2.2 (clean he) p hp).2 x hy⟩
  · exact .inl hy

private theorem same_live {a : AState Ty} {e : Ev Ty} {rs : List OwnRejection}
    (h : a.live.Nodup) (he : e.operands = []) : LiveStep c a e a.live rs := by
  exact ⟨h, fun _ => ⟨by simp [he], fun x hx => .inr ⟨hx, by simp [he]⟩⟩⟩

private theorem binders (c : Ctx Ty) (a : AState Ty) (bs : List (String × Nat)) (h : a.live.Nodup) :
    let b := bs.foldl (fun s z => (writeEffect c s (wholeOf z.1)).bind z.1) a
    b.live.Nodup ∧ ∀ x ∈ b.live, x ∈ a.live ∨ x ∈ bs.map Prod.fst := by
  apply fold_inv (fun b : AState Ty =>
    b.live.Nodup ∧ ∀ x ∈ b.live, x ∈ a.live ∨ x ∈ bs.map Prod.fst)
    ⟨h, fun _ hx => .inl hx⟩
  intro s hs z hz
  obtain ⟨hn, hm⟩ := bind_live (writeEffect c s (wholeOf z.1)) z.1 (by rw [write_live]; exact hs.1)
  rw [write_live] at hm
  refine ⟨hn, fun x hx => ?_⟩
  exact (hm x hx).elim (hs.2 x) (fun eq => .inr (eq ▸ List.mem_map_of_mem hz))

private theorem bound_live_all (c : Ctx Ty) (a : AState Ty) (xs : List String) (h : a.live.Nodup) :
    (xs.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) a).live.Nodup ∧
      ∀ x ∈ (xs.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) a).live, x ∈ a.live ∨ x ∈ xs := by
  apply fold_inv (fun b : AState Ty => b.live.Nodup ∧ ∀ x ∈ b.live, x ∈ a.live ∨ x ∈ xs)
    ⟨h, fun _ hx => .inl hx⟩
  intro s hs z hz
  obtain ⟨hn, hm⟩ := bind_live (writeEffect c s (wholeOf z)) z (by rw [write_live]; exact hs.1)
  rw [write_live] at hm
  exact ⟨hn, fun x hx => (hm x hx).elim (hs.2 x) (fun eq => .inr (eq ▸ hz))⟩

private theorem call_live (c : Ctx Ty) (a : AState Ty) (ha : a.live.Nodup)
    (args : List (Arg Ty)) (ws : List (RPlace Ty)) (d : List String)
    {e : Ev Ty} (ho : e.operands = ownOperands args) (hd : binds e = d) :
    LiveStep c a e (callStep c a args ws d).1.live (callStep c a args ws d).2 := by
  unfold callStep
  let f : AState Ty × List OwnRejection → Arg Ty → AState Ty × List OwnRejection :=
    fun (s, rs) arg => match arg with
      | .own l => let (s', rs') := useLeaf c s l; (s', rs ++ rs')
      | .ref p => (s, rs ++ (formationRejection c s p).toList)
  have hu : Used c a.live e.operands (args.foldl f (a, [])).1.live (args.foldl f (a, [])).2 := by
    rw [ho]
    apply used_fold c a ha args (fun z => match z with | .own l => some l | .ref _ => none) f
    rintro s rs (l | p)
    · exact ⟨_, rfl, fun h => use_one c s h l⟩
    · exact ⟨_, rfl, fun h => by simp [Used, f, h]⟩
  let afterWrites (s : AState Ty) :=
      (windowChanges c ws).foldl (fun b (x, w, k) =>
        endWindowRefs c b x w fun xl t => callKeeps c b k xl t)
        (ws.foldl (writeEffect c) s)
  have same (s : AState Ty) : (afterWrites s).live = s.live := by
    unfold afterWrites
    apply fold_inv (fun b : AState Ty => b.live = s.live)
    · exact fold_inv (fun b : AState Ty => b.live = s.live) rfl
        (fun b hb p _ => (write_live c b p).trans hb)
    rintro b hb ⟨x,w,k⟩ _
    exact (window_live _ _ _ _ _).trans hb
  generalize hargs : args.foldl _ (a, ([] : List OwnRejection)) = z
  have argFacts : Used c a.live e.operands z.1.live z.2 := by rw [← hargs]; exact hu
  obtain ⟨s, rs⟩ := z
  let errs := rs ++ (countedRejection c c.counted ((ws.flatMap (Kernel.resolve s)).map Loc.root)).toList
  have hb := bound_live_all c (afterWrites s) d (by rw [same]; exact argFacts.1)
  change LiveStep c a e (d.foldl (fun s x => (writeEffect c s (wholeOf x)).bind x) (afterWrites s)).live errs
  rw [same] at hb
  exact from_used argFacts hb.1 (by rw [hd]; exact hb.2) (fun h => (List.append_eq_nil_iff.mp h).1)



private theorem reinit {a : AState Ty} {p : RPlace Ty} {x : String}
    (hr : targetJudgment c a p = .reinit x) : p = wholeOf x := by
  obtain ⟨r, ss⟩ := p
  simp only [targetJudgment] at hr
  split at hr
  · rename_i y hy
    split at hr
    · repeat first | contradiction | split at hr
    split at hr <;> try contradiction
    rename_i hs
    cases hr
    have he : ss = [] := by simpa using hs
    subst ss
    cases r <;> simp [ownRoot] at hy
    simp [wholeOf, hy.2]
  · repeat first | contradiction | split at hr

private theorem event_live (c : Ctx Ty) (a : AState Ty) (ha : a.live.Nodup) (e : Ev Ty) :
    LiveStep c a e (evStep c a e).1.live (evStep c a e).2 := by
  cases e with
  | init x s | share x s =>
    have hu := uses c a ha s.leaves
    have hb := bind_live (useLeaves c a s.leaves).1 x hu.1
    simp only [evStep, AState.bind, write_live]
    apply from_used hu hb.1
    · simpa [binds] using hb.2
    · exact id
  | close x y =>
    have hu := uses c a ha [.use (wholeOf y) .move]
    have hb := bind_live (useLeaves c a [.use (wholeOf y) .move]).1 x hu.1
    simp only [evStep, AState.bind, write_live]
    refine ⟨hb.1, fun _ => ⟨by simp [Ev.operands], fun z hz => ?_⟩⟩
    exact (hb.2 z hz).elim (fun h => .inr ⟨hu.2.1 h, by simp [Ev.operands]⟩) (fun h => .inl (by simp [binds, h]))
  | assign p s =>
    have hu := uses c a ha s.leaves
    simp only [evStep]
    split
    · exact ⟨hu.1, by simp⟩
    split
    · exact ⟨hu.1, by simp⟩
    · rename_i x hx
      rw [write_live]
      have hb := bind_live (useLeaves c a s.leaves).1 x hu.1
      apply from_used hu hb.1 _ id
      simpa [binds, reinit hx, wholeOf, RPlace.wholeBinding] using hb.2
    · rw [write_live]
      exact from_used hu hu.1 (fun _ h => .inl h) id
  | select l _ bs _ | destructure l bs _ =>
    have hu := use_one c a ha l
    have hb := binders c (useLeaf c a l).1 bs hu.1
    exact from_used hu hb.1 hb.2 (fun h => (List.append_eq_nil_iff.mp h).1)
  | call _ args ws dest _ => exact call_live c a ha args ws dest rfl rfl
  | update p f args ws =>
    have h := call_live c a ha args ws [] (e := .update p f args ws) rfl rfl
    simp only [evStep]
    split
    · exact ⟨ha, by simp⟩
    split
    · exact ⟨h.1, by simp⟩
    · rw [write_live]; exact h
  | ret s r =>
    have hu := uses c a ha (s.flatMap Src.leaves)
    cases r with
    | some => exact ⟨hu.1, by simp [evStep]⟩
    | none =>
      exact from_used hu hu.1 (fun _ h => .inl h) id
  | swap =>
    simp only [evStep]
    split <;> simp only [write_live] <;> exact same_live ha rfl
  | read | test | branch | storeRef | transfer | join | atomicBegin | atomicEnd => exact same_live ha rfl
  | handle x q =>
    have hb := bind_live a x ha
    have hp : LiveStep c a (.handle x q) (a.bind x).live (accessRejection c a q).toList := by
      refine ⟨hb.1, fun _ => ⟨by simp [Ev.operands], ?_⟩⟩
      intro y hy
      exact (hb.2 y hy).elim (fun h => .inr ⟨h, by simp [Ev.operands]⟩)
        (fun h => .inl (by simp [binds, h]))
    simp only [evStep, AState.bind, write_live]
    exact hp
  | start _ args _ =>
    have hu := uses c a ha args
    exact from_used hu hu.1 (fun _ h => .inl h) id
  | joinOne x =>
    have hb := bind_live a x ha
    have hp : LiveStep c a (.joinOne x) (a.bind x).live [] := by
      refine ⟨hb.1, fun _ => ⟨by simp [Ev.operands], ?_⟩⟩
      intro y hy
      exact (hb.2 y hy).elim (fun h => .inr ⟨h, by simp [Ev.operands]⟩)
        (fun h => .inl (by simp [binds, h]))
    simp only [evStep, AState.bind, write_live]
    exact hp
  | input x t =>
    have hb := bind_live a x ha
    have hp : LiveStep c a (.input x t) (a.bind x).live [] := by
      refine ⟨hb.1, fun _ => ⟨by simp [Ev.operands], ?_⟩⟩
      intro y hy
      exact (hb.2 y hy).elim (fun h => .inr ⟨h, by simp [Ev.operands]⟩)
        (fun h => .inl (by simp [binds, h]))
    simp only [evStep, AState.bind, write_live]
    exact hp
  | formRef =>
    simp only [evStep, formRef]
    split <;> exact same_live ha rfl
  | formEntries =>
    simp only [evStep]
    split <;> exact same_live ha rfl
  | formRange =>
    simp only [evStep, formRange]
    split
    · exact same_live ha rfl
    unfold formRef
    split <;> exact same_live ha rfl
  | selectRef p v bs =>
    simp only [evStep]
    split
    · exact same_live ha rfl
    have hl : (selectRef a p v bs).live = a.live := by
      unfold selectRef
      exact fold_inv (fun s : AState Ty => s.live = a.live) rfl (fun _ h _ _ => h)
    rw [hl]; exact same_live ha rfl
  | pop b x =>
    have hb := bind_live a x ha
    simp only [evStep, popStep]
    split
    · exact same_live ha rfl
    have hp : LiveStep c a (.pop b x) (a.bind x).live [] := by
      refine ⟨hb.1, fun _ => ⟨by simp [Ev.operands], ?_⟩⟩
      intro y hy
      exact (hb.2 y hy).elim (fun h => .inr ⟨h, by simp [Ev.operands]⟩)
        (fun h => .inl (by simp [binds, h]))
    split
    · simp only [AState.bind, write_live, window_live]; exact hp
    · simp only [AState.bind, write_live, AState.invalidate]
      exact hp
  | scopeExit scopes =>
    refine ⟨List.Pairwise.sublist List.filter_sublist ha, fun _ => ⟨by simp [Ev.operands], ?_⟩⟩
    exact fun _ h => .inr ⟨(List.mem_filter.mp h).1, by simp [Ev.operands]⟩

/-- A live owner after an accepted event was written whole by that event
or was already live and was not one of its moved operands. -/
theorem live_after_event (c : Ctx Ty) (a : AState Ty) (ha : a.live.Nodup) (e : Ev Ty)
    (clean : (evStep c a e).2 = []) :
    (evStep c a e).1.live.Nodup ∧
    ∀ x ∈ (evStep c a e).1.live, x ∈ e.valueWrites ∨ (x ∈ a.live ∧
      ∀ p, Leaf.use p .move ∈ e.operands → ownRoot c p ≠ some x) := by
  have h := event_live c a ha e
  refine ⟨h.1, fun x hx => ((h.2 clean).2 x hx).imp_left ?_⟩
  cases e <;> try exact id
  all_goals simp [binds]

/-- Every operand an accepted event moves passes the judgment of a
consumption [OWN-1]. -/
theorem moved_operands_ok (c : Ctx Ty) (a : AState Ty) (ha : a.live.Nodup) (e : Ev Ty)
    (clean : (evStep c a e).2 = []) :
    ∀ p, Leaf.use p .move ∈ e.operands → consumeRejection c p = none :=
  ((event_live c a ha e).2 clean).1

/-! ## The consuming accesses of one event -/

private def staticTakes (xs : List (SAccess Ty)) := xs.filter fun z => z.kind == .consume

omit [DecidableEq Ty] in
private theorem static_append (xs ys : List (SAccess Ty)) :
    staticTakes (xs ++ ys) = staticTakes xs ++ staticTakes ys := List.filter_append _ _

omit [DecidableEq Ty] in
private theorem static_map {α : Type} (xs : List α) (f : α → SAccess Ty)
    (h : ∀ x, (f x).kind ≠ .consume) : staticTakes (xs.map f) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold staticTakes at *
    simp [h, ih]

omit [DecidableEq Ty] in
private theorem resolve_reads (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) :
    staticTakes (resolveAccesses kw c a p) = [] :=
  List.filter_eq_nil_iff.mpr fun _ h => by rw [resolveAccesses_read h]; decide

omit [DecidableEq Ty] in
private theorem valueRead_takes (c : Ctx Ty) (a : AState Ty) (p : RPlace Ty) : staticTakes (valueRead kw c a p) = [] :=
  List.filter_eq_nil_iff.mpr fun _ h => by rw [valueRead_read h]; decide

private def moves (ls : List (Leaf Ty)) : List (RPlace Ty) :=
  ls.filterMap fun
    | .use p .move => some p
    | _ => none

private def take (a : AState Ty) (p : RPlace Ty) : SAccess Ty :=
  ⟨.consume, Kernel.resolve a p, false, some p, none⟩

omit [DecidableEq Ty] in
private theorem leaf_takes (c : Ctx Ty) (a : AState Ty) (l : Leaf Ty) :
    staticTakes (leafAccesses kw c a l) = (moves [l]).map (take a) := by
  cases l with
  | lit => rfl
  | use p sp =>
    cases sp <;> simp only [leafAccesses, static_append, resolve_reads, valueRead_takes, List.nil_append] <;> rfl

omit [DecidableEq Ty] in
private theorem leaves_take (c : Ctx Ty) (a : AState Ty) (ls : List (Leaf Ty)) :
    staticTakes (ls.flatMap (leafAccesses kw c a)) = (moves ls).map (take a) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons, static_append, leaf_takes, ih]
    rw [show l :: ls = [l] ++ ls from rfl]
    simp only [moves, List.filterMap_append, List.map_append]

omit [DecidableEq Ty] in
private theorem args_take (c : Ctx Ty) (a : AState Ty) (args : List (Arg Ty)) :
    staticTakes (args.flatMap fun
      | .own l => leafAccesses kw c a l
      | .ref p => resolveAccesses kw c a p) = (moves (ownOperands args)).map (take a) := by
  induction args with
  | nil => rfl
  | cons z args ih =>
    rw [List.flatMap_cons, static_append, ih]
    cases z with
    | ref p => rw [resolve_reads]; rfl
    | own l =>
      rw [leaf_takes]
      change _ = (moves ([l] ++ ownOperands args)).map (take a)
      simp only [moves, List.filterMap_append, List.map_append]

/-- An event ending the step with another control cannot owe releases. -/
private def Ordinary (e : Ev Ty) : Prop :=
  e.endsStep = true → ∃ scopes, e = .scopeExit scopes

private def Pop (e : Ev Ty) : Prop := ∃ b x, e = .pop b x

private theorem event_takes (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    (ho : Ordinary e) (np : ¬ Pop e) :
    staticTakes (evAccesses kw c a k e) = (moves e.operands).map (take a) ∧
    e.edgeTakes = (moves e.operands).map some := by
  have binder (bs : List (String × Nat)) :
      staticTakes (bs.map fun z => (⟨.write, [bindingLoc z.1], false, none, none⟩ : SAccess Ty)) = [] :=
    static_map _ _ (by intros; simp)
  have covered (cov : List Nat) (b : Bool) :
      staticTakes (if b then cov.map fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ :
        SAccess Ty) else []) = [] := by
    split
    · exact static_map _ _ (by intros; simp)
    · rfl
  have tail (args : List (Arg Ty)) (b : Bool) :
      staticTakes (if b then (List.range args.length).map fun i =>
        (⟨.write, [bindingLoc (tempName "arg" i)], false, none, none⟩ : SAccess Ty) else []) = [] := by
    split
    · exact static_map _ _ (by intros; simp)
    · rfl
  have eq (ls : List (Leaf Ty)) :
      (ls.filterMap fun
        | .use p .move => some (some p)
        | _ => none) = (moves ls).map some := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      unfold moves at *
      cases l with
      | lit => exact ih
      | use p sp => cases sp <;> simp [ih]
  cases e <;> try solve | simp [Ordinary, Ev.endsStep] at ho
  case pop => exact (np ⟨_, _, rfl⟩).elim
  all_goals
    refine ⟨?_, by exact eq _⟩
    simp only [evAccesses, Ev.operands, static_append, resolve_reads, valueRead_takes, leaves_take, leaf_takes,
      binder, covered, tail, List.append_nil, List.nil_append]
    <;> try rfl
  case init => simp [staticTakes]
  case call => exact args_take _ _ _
  case assign p s =>
    cases targetJudgment c (useLeaves c a s.leaves).1 p <;>
      simp [staticTakes]
  case formRange => split <;> first | rfl | simp only [static_append, resolve_reads, List.nil_append]; rfl

private theorem take_count (c : Ctx Ty) (a : AState Ty) (k : Nat) (e : Ev Ty)
    (ho : Ordinary e) :
    (staticTakes (evAccesses kw c a k e)).length = e.edgeTakes.length := by
  by_cases hp : Pop e
  · obtain ⟨b, x, rfl⟩ := hp
    simp only [evAccesses, static_append, resolve_reads, List.nil_append]
    rfl
  obtain ⟨ht, he⟩ := event_takes c a k e ho hp
  rw [ht, he, List.length_map, List.length_map]

/-! ## Splitting the evidence at an event boundary -/

private structure Matched (c : Ctx Ty) (val : Valuation) (initial : Store) (bf : Nat → Option Store)
    (act : ActId) (as : List Access) (ss : List (SAccess Ty)) (dests : List Place) : Prop where
  accesses : accessesMatch c.tc val initial bf act dests as ss = true
  covered : ss.all (fun a => a.locs.all (underRow c.tc c.proves c.body.row (a.kind != .read))) = true

variable {initial : Store} {bf : Nat → Option Store} {as bs : List Access} {ss ts : List (SAccess Ty)}
  {dests : List Place}

/-- The accesses after the first `xs.length` read the stores `bf` gives from
that index on. -/
private theorem Matched.split (h : Matched c val initial bf act as (ss ++ ts) dests) :
    ∃ xs ys, as = xs ++ ys ∧ Matched c val initial bf act xs ss dests ∧
      Matched c val initial (fun n => bf (n + xs.length)) act ys ts dests := by
  induction ss generalizing as bf with
  | nil => exact ⟨[], as, rfl, ⟨rfl, rfl⟩, h⟩
  | cons s ss ih =>
    obtain ⟨ha, hc⟩ := h
    cases as with
    | nil => simp [accessesMatch] at ha
    | cons z zs =>
      simp only [List.cons_append, accessesMatch, List.all_cons, Bool.and_eq_true] at ha hc
      obtain ⟨xs, ys, rfl, hx, hy⟩ := ih (as := zs) (bf := fun n => bf (n + 1)) ⟨ha.2, hc.2⟩
      exact ⟨z :: xs, ys, rfl,
        ⟨Bool.and_eq_true_iff.mpr ⟨ha.1, hx.accesses⟩, Bool.and_eq_true_iff.mpr ⟨hc.1, hx.covered⟩⟩, hy⟩

private theorem Matched.count (h : Matched c val initial bf act as ss dests) :
    (consumes as).length = (staticTakes ss).length := by
  have hm := h.accesses
  clear h
  induction as generalizing ss bf with
  | nil => cases ss <;> first | rfl | contradiction
  | cons a as ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp hm
      obtain ⟨_, _, ha⟩ := any_witness ha
      have hk : a.kind = s.kind := beq_iff_eq.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ha).1).1).1
      unfold consumes staticTakes at *
      simp only [List.filter_cons, hk]
      split <;> simp only [List.length_cons, ih ht]

omit [DecidableEq Ty] in
private theorem Takes.split {xs ys : List (Option (RPlace Ty))}
    (h : Takes (xs ++ ys) (as ++ bs)) (hl : as.length = xs.length) :
    Takes xs as ∧ Takes ys bs := by
  induction xs generalizing as with
  | nil => cases as <;> simp at hl; exact ⟨.nil, h⟩
  | cons x xs ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      cases h with
      | cons part tail =>
        obtain ⟨hx, hy⟩ := ih tail (by simpa using hl)
        exact ⟨.cons part hx, hy⟩

private theorem Matched.taken (h : Matched c val initial bf act as ss dests)
    {z : Access} (hz : z ∈ consumes as) :
    ∃ s ∈ staticTakes ss, ∃ l ∈ s.locs, underRow c.tc c.proves c.body.row true l = true ∧
      ∃ w, concretizesB c.tc val w act l z.place = true := by
  induction as generalizing ss bf with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨hm, hc⟩ := h
    cases ss with
    | nil => contradiction
    | cons s ss =>
      simp only [accessesMatch, List.all_cons, Bool.and_eq_true] at hm hc
      obtain ⟨ha, hk⟩ := List.mem_filter.mp hz
      rcases List.mem_cons.mp ha with rfl | ha
      · obtain ⟨_, _, hm1⟩ := any_witness hm.1
        simp only [accessMatches, Bool.and_eq_true] at hm1
        obtain ⟨l, hl, hg⟩ := List.any_eq_true.mp hm1.2
        have he : s.kind = .consume := (beq_iff_eq.mp hm1.1.1.1).symm.trans (beq_iff_eq.mp hk)
        refine ⟨s, List.mem_filter.mpr ⟨.head _, by simp [he]⟩, l, hl, ?_, _, (Bool.and_eq_true_iff.mp hg).1⟩
        have hu := List.all_eq_true.mp hc.1 l hl
        rw [he] at hu
        exact hu
      obtain ⟨u, hu, rest⟩ := ih ⟨hm.2, hc.2⟩ (List.mem_filter.mpr ⟨ha, hk⟩)
      exact ⟨u, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hu).1,
        (List.mem_filter.mp hu).2⟩, rest⟩


omit [DecidableEq Ty] in
private theorem move_mem {ls : List (Leaf Ty)} {p : RPlace Ty} :
    p ∈ moves ls ↔ .use p .move ∈ ls := by
  constructor
  · intro h
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp h
    cases l with
    | lit => contradiction
    | use q sp =>
      cases sp with
      | bare => contradiction
      | move =>
        have eq : q = p := Option.some.inj he
        subst q
        exact hl
  · exact fun h => List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- A checked move consuming a binding kills that binding. A state-rooted
operand cannot switch to a binding through an unresolved dereference. -/
private theorem consumes_binding {p : RPlace Ty} {a : AState Ty} {x : String} {l : Loc Ty}
    (hc : consumeRejection c p = none) (hl : l ∈ Kernel.resolve a p)
    (hu : underRow c.tc c.proves c.body.row true l = true)
    (hq : concretizesB c.tc val initial act l (Place.binding act x) = true) :
    ownRoot c p = some x ∧ c.body.isOwn x = true := by
  obtain ⟨r, steps⟩ := p
  have direct : l = .path ⟨r, steps⟩ := by
    cases r <;> try exact List.mem_singleton.mp hl
    cases steps with
    | nil => exact List.mem_singleton.mp hl
    | cons s ss =>
      cases s <;> try exact List.mem_singleton.mp hl
      simp [consumeRejection, ownRoot] at hc
  subst l
  have nd : ∀ s ∈ steps, s ≠ .deref := by
    have h := (Bool.and_eq_true_iff.mp hu).1
    simp [Loc.known, RPlace.hasDeref] at h
    exact fun s hs he => h (he ▸ hs)
  have hsel : Place.binding act x ∈ selPlaces c.tc val initial act ⟨r, steps⟩ :=
    List.contains_iff_mem.mp hq
  rw [ov_selPlaces, ov_conc_fold] at hsel
  obtain ⟨q, hr, he⟩ := ov_fold_covers_nd _ nd _ _ (ov_places_reach hsel) (.inl rfl)
  have eq : Root.binding act x = q.root := (ov_covers_iff.mp he).1
  cases r with
  | binding y =>
    rw [ov_reach_one.mp hr] at eq
    have hxy : x = y := (Root.binding.inj eq).2
    subst y
    have hn : StepR.deref ∉ steps := fun h => nd _ h rfl
    by_cases ho : c.body.isOwn x = true
    · simp [ownRoot, ho, hn]
    · simp [consumeRejection, ownRoot, ho] at hc
  | constant | refParam => simp [consumeRejection, ownRoot] at hc
  | state y =>
    simp only [rootSel] at hr
    split at hr
    · rw [ov_reach_one.mp hr] at eq
      contradiction
    · exact absurd hr ov_reach_none

private theorem Matched.moved {a : AState Ty} {ls : List (Leaf Ty)}
    (hm : Matched c val initial bf act as ss dests)
    (takes : staticTakes ss = (moves ls).map (take a))
    (ok : ∀ p, .use p .move ∈ ls → consumeRejection c p = none)
    {z : Access} (hz : z ∈ consumes as) {x : String} (hx : z.place = Place.binding act x) :
    c.body.isOwn x = true ∧ ∃ p, .use p .move ∈ ls ∧ ownRoot c p = some x := by
  obtain ⟨s, hs, l, hl, hu, _, hq⟩ := hm.taken hz
  rw [takes] at hs
  obtain ⟨p, h, rfl⟩ := List.mem_map.mp hs
  rw [hx] at hq
  have hp := move_mem.mp h
  obtain ⟨hr, hb⟩ := consumes_binding (a := a) (ok p hp) hl hu hq
  exact ⟨hb, p, hp, hr⟩

private theorem killed {a : AState Ty} {k : Nat} {e : Ev Ty}
    (ho : Ordinary e) (hm : Matched c val initial bf act as (evAccesses kw c a k e) [])
    (ht : Takes e.edgeTakes (consumes as))
    (ok : ∀ p, .use p .move ∈ e.operands → consumeRejection c p = none)
    {z : Access} (hz : z ∈ consumes as) {x : String} (hx : z.place = Place.binding act x) :
    c.body.isOwn x = true ∧ ∃ p, .use p .move ∈ e.operands ∧ ownRoot c p = some x := by
  by_cases hp : Pop e
  · obtain ⟨b, y, rfl⟩ := hp
    generalize consumes as = cs at ht hz
    change Takes [none] cs at ht
    cases ht with
    | cons part tail =>
      cases tail
      have he := List.mem_singleton.mp hz
      subst z
      exact (part rfl (by rw [hx]; rfl)).elim
  exact hm.moved (event_takes c a k e ho hp).1 ok hz hx

/-! ## Values written before cleanup -/

private def FilledBy (xs : List (SAccess Ty)) (x : String) : Prop :=
  ∃ pre post, xs = pre ++ post ∧ (∃ pl, (⟨.write, [bindingLoc x], false, pl, none⟩ : SAccess Ty) ∈ post) ∧
    staticTakes post = []

private theorem preserves {x : String} {live : String → Prop} (h : live x)
    (hn : ∀ a ∈ consumes as, a.place ≠ Place.binding act x) :
    as.foldl (advance act) live x := by
  apply fold_inv (fun l : String → Prop => l x) h
  intro l hl a ha
  exact .inr ⟨hl, fun hc => hn a (List.mem_filter.mpr ⟨ha, by simp [hc]⟩)⟩

private theorem Matched.writes {x : String} {pl : Option (RPlace Ty)} (h : Matched c val initial bf act as ss dests)
    (hw : (⟨.write, [bindingLoc x], false, pl, none⟩ : SAccess Ty) ∈ ss) :
    ∃ a ∈ as, a.kind = .write ∧ a.place = Place.binding act x := by
  have hm := h.accesses
  clear h
  induction ss generalizing as bf with
  | nil => contradiction
  | cons s ss ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      simp only [accessesMatch, Bool.and_eq_true] at hm
      rcases List.mem_cons.mp hw with he | ht
      · subst s
        obtain ⟨_, _, hm1⟩ := any_witness hm.1
        simp only [accessMatches, Bool.and_eq_true] at hm1
        obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp hm1.2
        have eq : l = bindingLoc x := List.mem_singleton.mp hl
        subst l
        exact ⟨a, .head _, beq_iff_eq.mp hm1.1.1.1, binding_eq (Bool.and_eq_true_iff.mp hc).1⟩
      obtain ⟨z, hz, h⟩ := ih ht hm.2
      exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

private theorem Matched.fills {x : String} (h : Matched c val initial bf act as ss dests)
    (hw : FilledBy ss x) (live : String → Prop) : as.foldl (advance act) live x := by
  obtain ⟨pre, post, rfl, ⟨_, hwrite⟩, hn⟩ := hw
  obtain ⟨xs, ys, rfl, _, hm⟩ := h.split
  obtain ⟨a, ha, hk, hp⟩ := hm.writes hwrite
  have he := hm.count
  rw [hn, List.length_nil, List.length_eq_zero_iff] at he
  obtain ⟨left, right, eq⟩ := List.append_of_mem ha
  rw [eq, List.foldl_append, List.foldl_append, List.foldl_cons]
  apply preserves (.inl ⟨hk, hp⟩)
  intro z hz
  have hsub : z ∈ consumes ys := by
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h₁), h₂⟩
  rw [he] at hsub
  contradiction

omit [DecidableEq Ty] in
private theorem filled_binder (bs : List (String × Nat)) (pre post : List (SAccess Ty))
    (hn : staticTakes post = []) (x : String) (hx : x ∈ bs.map Prod.fst) :
    FilledBy (pre ++ bs.map (fun z => ⟨.write, [bindingLoc z.1], false, none, none⟩) ++ post) x := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  refine ⟨pre, _, List.append_assoc .., ⟨_, List.mem_append_left post (List.mem_map_of_mem hz)⟩, ?_⟩
  rw [static_append, static_map _ _ (by intros; simp), hn]; rfl

omit [DecidableEq Ty] in
private theorem covered_writes (k : Nat) (cov : List Nat) (b : Bool) :
    staticTakes (if b then cov.map fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ :
      SAccess Ty) else []) = [] := by
  split
  · exact static_map _ _ (by intros; simp)
  · rfl

private theorem bound_filled {a : AState Ty} {k : Nat} {e : Ev Ty}
    (ho : Ordinary e) (hf : ∀ f args ws d ds, e ≠ .call f args ws (d :: ds) true)
    {x : String} (hx : x ∈ binds e) : FilledBy (evAccesses kw c a k e) x := by
  cases e <;> try solve | simp [Ordinary, Ev.endsStep] at ho
  all_goals simp only [binds, List.not_mem_nil, List.mem_singleton] at hx
  case init =>
    subst x
    exact ⟨_, [_], rfl, ⟨_, .head _⟩, rfl⟩
  case assign p src =>
    obtain ⟨r, path⟩ := p
    cases r <;> cases path <;> simp [RPlace.wholeBinding] at hx
    subst x
    exact ⟨_, [_], rfl, ⟨_, .head _⟩, rfl⟩
  case select l v bs cov =>
    exact filled_binder bs _ _ (covered_writes k cov l.consumes) x hx
  case destructure l bs cov =>
    exact filled_binder bs _ _ (covered_writes k cov l.consumes) x hx
  case call f args ws d tail =>
    cases tail <;> cases d <;> simp [Ordinary, Ev.endsStep] at ho hx
    exact (hf _ _ _ _ _ rfl).elim
  case pop b dest =>
    subst x
    -- The element take precedes the length update, and the result write follows both.
    have writes (r s t u : SAccess Ty) (ls : List (Loc Ty)) (pl : Option (RPlace Ty)) :
        FilledBy (resolveAccesses kw c a b ++ [r, s, t, u,
          ⟨.write, ls, false, pl, none⟩, ⟨.write, [bindingLoc dest], false, none, none⟩]) dest := by
      let post : List (SAccess Ty) := [⟨.write, ls, false, pl, none⟩, ⟨.write, [bindingLoc dest], false, none, none⟩]
      exact ⟨resolveAccesses kw c a b ++ [r, s, t, u], post,
        (List.append_assoc (resolveAccesses kw c a b) [r, s, t, u] post).symm, ⟨_, .tail _ (.head _)⟩, rfl⟩
    exact writes _ _ _ _ _ _

/-! ## Sources of temporary releases -/

omit [DecidableEq Ty] in
private theorem reserved (kind : String) (i : Nat) : machineName (tempName kind i) = true := by
  have h (x : String) : ("$" ++ x).startsWith "$" = true := by
    rw [String.startsWith_string_iff, String.toList_append]
    exact ⟨_, rfl⟩
  change machineName ("$" ++ kind ++ toString i) = true
  rw [String.append_assoc]
  simp [machineName, h]

omit [DecidableEq Ty] in
private theorem full_flat {α : Type} {xs : List α} {f : α → List (Loc Ty × Ty)}
    (h : ∀ x ∈ xs, Full c val store act (f x)) : Full c val store act (xs.flatMap f) := by
  intro l t hm
  obtain ⟨x, hx, hl⟩ := List.mem_flatMap.mp hm
  exact h x hx l t hl

private def PartsPresent (c : Ctx Ty) (val : Valuation) (store : Store) (act : ActId)
    (xs : List (Option (RPlace Ty))) : Prop :=
  ∀ p, some p ∈ xs → Full c val store act (siblingReleases c p)

private theorem leaf_full {ls : List (Leaf Ty)} {l : Leaf Ty}
    (h : ∀ p, .use p .move ∈ ls → Full c val store act (siblingReleases c p))
    (hl : l ∈ ls) : Full c val store act (leafSiblings c l) := by
  cases l with
  | lit => exact empty
  | use p sp => cases sp with
    | bare => exact empty
    | move => exact h p hl

omit [DecidableEq Ty] in
private theorem covered_full {k : Nat} {pre : List (SAccess Ty)}
    {fields : List Ty} {cov : List Nat}
    (h : ∀ x, machineName x = true → FilledBy
      (pre ++ cov.map fun i => (⟨.write, [bindingLoc (coverName k i)], false, none, none⟩ : SAccess Ty)) x →
        present act store x) :
    Full c val store act (cov.filterMap fun i => (fields[i]?).map fun t => (bindingLoc (coverName k i), t)) := by
  intro l t hm q hq
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
  obtain ⟨ty, _, eq⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  rw [binding_eq hq]
  exact h _ (reserved _ _) ⟨pre, _, rfl, ⟨_, List.mem_map_of_mem hi⟩, covered_writes k cov true⟩

private theorem temp_full {a : AState Ty} {k : Nat} {e : Ev Ty}
    (ho : Ordinary e) (parts : PartsPresent c val store act e.edgeTakes)
    (hw : ∀ x, machineName x = true → FilledBy (evAccesses kw c a k e) x → present act store x) :
    Full c val store act (evTempReleases c a k e) := by
  by_cases hp : Pop e
  · obtain ⟨_, _, rfl⟩ := hp; exact empty
  have leaf : ∀ l ∈ e.operands, Full c val store act (leafSiblings c l) := by
    intro l hl
    refine leaf_full ?_ hl
    intro p hm
    apply parts
    rw [(event_takes (kw := kw) c a k e ho hp).2]
    exact List.mem_map_of_mem (move_mem.mpr hm)
  cases e <;> try exact empty
  all_goals try solve | simp [Ordinary, Ev.endsStep] at ho
  case init => exact full_flat leaf
  case assign p s =>
    have h := full_flat (xs := s.leaves) leaf
    simp only [evTempReleases]
    split <;> try exact h
    rename_i t hd ht
    apply combine h
    apply whole
    apply hw _ (reserved _ _)
    simp only [evAccesses, hd]
    rw [List.append_assoc]
    exact ⟨_, _, rfl, ⟨none, by simp⟩, rfl⟩
  case call f args ws d tail =>
    apply full_flat
    intro arg ha
    cases arg with
    | ref => exact empty
    | own l => exact leaf l (List.mem_filterMap.mpr ⟨_, ha, rfl⟩)
  case select l v bs cov =>
    simp only [evTempReleases, evAccesses] at *
    apply combine (leaf l (.head _))
    split
    · rename_i h
      rw [ite_eq_left h] at hw
      exact covered_full hw
    · exact empty
  case destructure l bs cov =>
    simp only [evTempReleases, evAccesses] at *
    apply combine (leaf l (.head _))
    split
    · rename_i h
      rw [ite_eq_left h] at hw
      exact covered_full hw
    · exact empty

omit [DecidableEq Ty] in
private theorem scope_full {a : AState Ty} {scopes : List (List String)}
    (live : ∀ x ∈ a.live, present act store x) :
    Full c val store act ((edgeReleases c.body a scopes).map fun z => (bindingLoc z.1, z.2)) := by
  intro l t hm q hq
  obtain ⟨⟨x, u⟩, hx, he⟩ := List.mem_map.mp hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [binding_eq hq]
  obtain ⟨sc, _, hsc⟩ := List.mem_flatMap.mp hx
  obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hsc
  split at hy <;> try contradiction
  split at hy <;> try contradiction
  rename_i h
  cases hy
  exact live _ (List.contains_iff_mem.mp h)

private def Clean (c : Ctx Ty) (a : AState Ty) (es : List (Ev Ty)) : Prop :=
  ∀ pre e post, es = pre ++ e :: post →
    (evStep c (pre.foldl (fun s z => (evStep c s z).1) a) e).2 = []

/-! ## Occupancy when a call saves a destination [FN-3]

The destination of a call can itself be passed by reference. Its old
value then has to be present even though the result is pending. Follow
the same whole writes and consumptions as for cleanup. A call has no
cleanup premise, so locate a pop's slot by the row's own accesses. -/

private def PopSlots (kw : ReadWidths) (c : Ctx Ty) (a : AState Ty) (k : Nat) (es : List (Ev Ty))
    (as : List Access) : Prop :=
  ∀ pre p y post, es = pre ++ .pop p y :: post →
    let before := pre.foldl (fun s e => (evStep c s e).1) a
    let n := (nodeAccessesFrom kw c k a pre).length + (resolveAccesses kw c before p).length
    ∃ z, as[n + 3]? = some z ∧ z.kind = .consume ∧ z.place.path ≠ []

private theorem pop_slots {C : Type} [Code C P] (d : RowDone C P Ty) :
    PopSlots d.widths d.context d.input 0 d.node.evs (RowEvent.accesses d.events) := by
  intro pre p y post he
  obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨_, he.symm⟩
  obtain ⟨t, q, last, len, head, cap, z, put, shorten, _, _, step, batch, _, _, _, hk, _, hz, _⟩ :=
    (rowPrefixWindows C P Ty d).1 pre s prior cut p y post he
  refine ⟨z, ?_, hk, ?_⟩
  · have at3 := congrArg (fun xs : List Access => xs[3]?) batch
    change ((_ : List Access).take 6)[3]? = some z at at3
    rw [List.getElem?_take_of_lt (by decide : 3 < 6), List.getElem?_drop,
      (d.toRowRun.capturePositions pre).2.1, (d.toRowRun.capturePositions pre).2.2.1] at at3
    exact at3
  · unfold formationStep at step
    split at step <;> try contradiction
    simp only [selStep] at step
    obtain ⟨⟨n, h, cap⟩, _, rfl⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨i, _, eq⟩ := List.mem_map.mp (show z.place ∈ slotPlaces (d.R.tc.subscript t) q h cap
      (partOffsets .last n cap) from hz)
    rw [← eq]
    simp [Place.below, Layout.slotPath]

private theorem call_present {a : AState Ty} {k : Nat} {fn : Nat} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} {dest : List String} {x : String}
    (pre : List (Ev Ty)) (live : String → Prop)
    (nd : a.live.Nodup) (enter : ∀ y ∈ a.live, live y)
    (clean : Clean c a (pre ++ [.call fn args ws dest false]))
    (ord : ∀ e ∈ pre, e.endsStep = false ∧ e.isTailCall = false)
    (pop : PopSlots kw c a k (pre ++ [.call fn args ws dest false]) as)
    (hm : Matched c val initial bf act as (nodeAccessesFrom kw c k a
      (pre ++ [.call fn args ws dest false])) dests)
    (alive : x ∈ (pre.foldl (fun s e => (evStep c s e).1) a).live)
    (keep : ∀ p, Arg.own (.use p .move) ∈ args → ownRoot c p ≠ some x) :
    as.foldl (advance act) live x := by
  induction pre generalizing a k as bf live with
  | nil =>
    have ok := ((event_live c a nd (.call fn args ws dest false)).2
      (clean [] _ [] rfl)).1
    apply preserves (enter x alive)
    intro z hz eq
    have takes : staticTakes (nodeAccessesFrom kw c k a ([] ++ [.call fn args ws dest false])) =
        (moves (ownOperands args)).map (take a) := by
      simp only [List.nil_append, nodeAccessesFrom, evAccesses, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      exact args_take c a args
    obtain ⟨_, p, hp, root⟩ := hm.moved takes ok hz eq
    obtain ⟨arg, ha, leaf⟩ := List.mem_filterMap.mp hp
    cases arg with
    | ref => contradiction
    | own l =>
      have eq : l = .use p .move := Option.some.inj leaf
      subst l
      exact keep p ha root
  | cons e pre ih =>
    obtain ⟨ends, tail⟩ := ord e (.head _)
    have ho : Ordinary e := by simp [Ordinary, ends]
    obtain ⟨hn, he⟩ := event_live c a nd e
    obtain ⟨movesOk, after⟩ := he (clean [] e _ rfl)
    rw [List.cons_append, nodeAccessesFrom] at hm
    obtain ⟨xs, ys, rfl, hx, hy⟩ := hm.split
    have len := accessesMatch_length hx.accesses
    rw [List.foldl_append]
    refine ih _ hn ?_ (fun pre' z post eq =>
      clean (e :: pre') z post (congrArg (List.cons e) eq))
      (fun z hz => ord z (List.mem_cons_of_mem _ hz)) ?_ hy alive
    · intro y h
      rcases after y h with hb | ⟨old, safe⟩
      · refine hx.fills (bound_filled ho ?_ hb) live
        rintro _ _ _ _ _ rfl
        cases tail
      apply preserves (enter y old)
      intro z hz eq
      by_cases isPop : Pop e
      · obtain ⟨p, name, rfl⟩ := isPop
        obtain ⟨w, hw, hwk, hwp⟩ := pop [] p name _ rfl
        change (xs ++ ys)[0 + (resolveAccesses kw c a p).length + 3]? = some w at hw
        have lt : 0 + (resolveAccesses kw c a p).length + 3 < xs.length := by
          rw [len]
          simp [evAccesses]
        rw [List.getElem?_append_left lt] at hw
        have count : (consumes xs).length = 1 :=
          hx.count.trans (take_count c a k _ ho)
        obtain ⟨one, only⟩ := List.length_eq_one_iff.mp count
        have mem : w ∈ consumes xs := List.mem_filter.mpr ⟨List.mem_of_getElem? hw, by simp [hwk]⟩
        rw [only] at mem hz
        have same := (List.mem_singleton.mp mem).trans (List.mem_singleton.mp hz).symm
        exact hwp (by rw [same, eq]; rfl)
      obtain ⟨_, p, hp, root⟩ := hx.moved (event_takes c a k e ho isPop).1 movesOk hz eq
      exact safe p hp root
    · intro before p name post eq
      obtain ⟨z, hz, rest⟩ := pop (e :: before) p name post (congrArg (List.cons e) eq)
      simp only [List.foldl_cons, nodeAccessesFrom, List.length_append, ← len, Nat.add_assoc] at hz
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hz
      exact ⟨z, hz, rest⟩

/-- A binding live just before an ordinary call still holds a value in
the store that enters the callee if none of the arguments moves it.
The destination itself need not be dead. -/
theorem present_at_call {C : Type} [Code C P] (d : RowDone C P Ty)
    {fn : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {dest : List String} {x : String}
    (last : d.node.evs = d.node.evs.dropLast ++ [.call fn args ws dest false])
    (tail : d.node.evs.any Ev.isTailCall = false)
    (alive : x ∈ (stateBeforeLast d.context d.input d.node.evs).live)
    (keep : ∀ p, Arg.own (.use p .move) ∈ args → ownRoot d.context p ≠ some x) :
    d.store.holds (Place.binding d.f.act x) = true := by
  have ins := Realized.ins_of_stateAt d.body d.state
  have atNode : nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
    simp [nodeAt?, d.body, ins, d.atNode, RowRun.context, ctxAt]
  obtain ⟨accepted, formed, _, _, _, rows, _⟩ := d.reached.1
  have hf := nodeFormed_of_programFormed formed atNode
  simp only [nodeFormed, Bool.and_eq_true, and_assoc] at hf
  have entered : ∀ y ∈ d.input.live, present d.f.act d.m.store y := by
    intro y hy
    have own := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (nodeFormed_of_programFormed formed atNode)).2 y hy
    have fit := d.agrees
    simp only [frameAgrees, fitsIn, liveFit, Bool.and_eq_true, List.all_eq_true] at fit
    have atY := fit.1.1.1.1.1 y hy
    cases hd : d.b.decl? y with
    | none => simp [RowRun.context, ctxAt, Body.isOwn, hd] at own
    | some pair =>
      obtain ⟨t, mode⟩ := pair
      cases mode with
      | ref => simp [RowRun.context, ctxAt, Body.isOwn, hd] at own
      | own =>
        rw [hd] at atY
        exact holds_of_holdsFitExcept_nil atY
  obtain ⟨_, pass⟩ := Joins.final_pass accepted formed d.body
  have lt := (List.getElem?_eq_some_iff.mp d.atNode).1
  have nd : d.input.live.Nodup := by
    rw [(pass.atNode lt).before] at ins
    exact Option.some.inj (Option.some.inj ins) ▸ (pass.goodAt lt).1.liveNodup
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched : Matched d.context (d.R.val d.m d.f) d.m.store d.snapshot d.f.act
      (RowEvent.accesses d.events) (nodeAccesses d.widths d.context d.input d.node.evs) d.ctl.pendingDest :=
    ⟨acts.1.2, nodeAccessesUnderRow atNode rows⟩
  have clean : Clean d.context d.input d.node.evs := event_not_rejected accepted atNode
  have pop := pop_slots d
  rw [last] at matched clean pop
  refine run_present d.f.act d.result x ?_
  refine call_present d.node.evs.dropLast _ nd entered clean ?_ pop matched alive keep
  intro e he
  refine ⟨by simpa using List.all_eq_true.mp hf.1 e he, ?_⟩
  have mem : e ∈ d.node.evs := by rw [last]; exact List.mem_append_left _ he
  cases eq : e.isTailCall with
  | false => rfl
  | true => exact Bool.noConfusion (tail.symm.trans (List.any_eq_true.mpr ⟨e, mem, eq⟩))

private theorem exits_take_nothing (c : Ctx Ty) (es : List (Ev Ty)) (exits : ∀ e ∈ es, e.isScopeExit = true) :
    ∀ k a, staticTakes (nodeAccessesFrom kw c k a es) = [] := by
  induction es with
  | nil => exact fun _ _ => rfl
  | cons e es ih =>
    intro k a
    have rest := ih (fun x hx => exits x (List.mem_cons_of_mem _ hx)) (k + 1) (evStep c a e).1
    have here := exits e List.mem_cons_self
    cases e <;> simp only [Ev.isScopeExit, Bool.false_eq_true] at here
    simpa only [nodeAccessesFrom, evAccesses, List.nil_append] using rest

private theorem tail_filled (c : Ctx Ty) {fn : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    {dest : List String} {post : List (Ev Ty)} (exits : ∀ e ∈ post, e.isScopeExit = true) {i : Nat}
    (lt : i < args.length) (pre : List (Ev Ty)) :
    ∀ k a, FilledBy (nodeAccessesFrom kw c k a (pre ++ .call fn args ws dest true :: post)) (tempName "arg" i) := by
  induction pre with
  | nil =>
    intro k a
    simp only [List.nil_append, nodeAccessesFrom, evAccesses, ↓reduceIte]
    refine ⟨_, _, List.append_assoc .., ⟨none, List.mem_append_left _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr lt, rfl⟩)⟩, ?_⟩
    rw [static_append, static_map _ _ (by intros; simp), exits_take_nothing c post exits]
    rfl
  | cons e pre ih =>
    intro k a
    obtain ⟨before, after, eq, fills, takes⟩ := ih (k + 1) (evStep c a e).1
    exact ⟨evAccesses kw c a k e ++ before, after,
      by rw [List.cons_append, nodeAccessesFrom, eq, List.append_assoc], fills, takes⟩

/-- The row of a node with a self-tail call leaves a value in the argument
temporary of each argument [FN-10]: only scope exits come after the call, and
they consume nothing. -/
theorem present_after_tail {C : Type} [Code C P] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok store evs ctl)
    {fn j : Nat} {b : Body Ty} {node : Node Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) {pre post : List (Ev Ty)} {callee : Nat}
    {args : List (Arg Ty)} {ws : List (RPlace Ty)} {dest : List String}
    (events : node.evs = pre ++ .call callee args ws dest true :: post)
    (exits : ∀ e ∈ post, e.isScopeExit = true) {i : Nat} (lt : i < args.length) :
    (store.root? (.binding f.act (tempName "arg" i))).isSome = true := by
  obtain ⟨fn', j', point', realized⟩ := realizes_at reach.1 run
  have exec := res
  unfold Realized.result at exec
  rw [exec] at realized
  obtain ⟨c, a, node', at_, acts, _⟩ := stepRealizes_ok realized
  obtain ⟨b', body', _, atNode', _⟩ := nodeAt?_some at_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
  obtain rfl : b = b' := Option.some.inj (body.symm.trans body')
  obtain rfl : node = node' := Option.some.inj (atNode.symm.trans atNode')
  obtain ⟨_, _, _, _, _, rows, _⟩ := reach.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched : Matched c (R.val m f) m.store _ f.act (RowEvent.accesses evs) (nodeAccesses (keyWidths (R.val m f)) c a node.evs)
      ctl.pendingDest := ⟨acts.1.2, nodeAccessesUnderRow at_ rows⟩
  have filled : FilledBy (nodeAccesses (keyWidths (R.val m f)) c a node.evs) (tempName "arg" i) := by
    rw [events]
    exact tail_filled c exits lt pre 0 a
  exact run_present f.act res _ (matched.fills filled _)

/-! ## Induction over events of a successful cleanup row -/

private theorem node_full (c : Ctx Ty) (val : Valuation) (initial store : Store) (act : ActId)
    (names : ∀ x, c.body.isOwn x = true → machineName x = false)
    (a : AState Ty) (k : Nat) (es : List (Ev Ty)) (as : List Access) (live : String → Prop)
    (nd : a.live.Nodup) (enter : ∀ x ∈ a.live, live x)
    (clean : Clean c a es) (ord : ∀ e ∈ es, Ordinary e)
    (unbound : ∀ f args ws d ds, Ev.call f args ws (d :: ds) true ∉ es)
    (hm : Matched c val initial bf act as (nodeAccessesFrom kw c k a es) [])
    (ht : Takes (es.flatMap Ev.edgeTakes) (consumes as))
    (hp : PartsPresent c val store act (es.flatMap Ev.edgeTakes))
    (done : ∀ x, as.foldl (advance act) live x → present act store x) :
    Full c val store act (nodeReleasesFrom c k a es).1 ∧
      ∀ x, machineName x = true → live x → present act store x := by
  induction es generalizing a k as live bf with
  | nil =>
    cases as with
    | nil => exact ⟨empty, fun x _ h => done x h⟩
    | cons =>
      have h := hm.accesses
      simp [nodeAccessesFrom, accessesMatch] at h
  | cons e es ih =>
    have ho := ord e (.head _)
    have ok : (evStep c a e).2 = [] := clean [] e es rfl
    obtain ⟨hn, he⟩ := event_live c a nd e
    obtain ⟨movesOk, after⟩ := he ok
    rw [nodeAccessesFrom] at hm
    obtain ⟨xs, ys, rfl, hx, hy⟩ := hm.split
    rw [List.flatMap_cons] at hp ht
    rw [show consumes (xs ++ ys) = consumes xs ++ consumes ys from List.filter_append _ _] at ht
    obtain ⟨htx, hty⟩ := ht.split (hx.count.trans (take_count c a k e ho))
    rw [List.foldl_append] at done
    have carries : ∀ x ∈ (evStep c a e).1.live, xs.foldl (advance act) live x := by
      intro x h
      rcases after x h with hb | ⟨old, safe⟩
      · refine hx.fills (bound_filled ho ?_ hb) live
        rintro _ _ _ _ _ rfl
        exact unbound _ _ _ _ _ (.head _)
      apply preserves (enter x old)
      intro z hz eq
      obtain ⟨_, p, hmove, hroot⟩ := killed ho hx htx movesOk hz eq
      exact safe p hmove hroot
    have tailClean : Clean c (evStep c a e).1 es :=
      fun pre z post he => clean (e :: pre) z post (congrArg (List.cons e) he)
    obtain ⟨rest, keep⟩ := ih _ (k + 1) ys _ hn carries tailClean
      (fun z hz => ord z (List.mem_cons_of_mem _ hz))
      (fun f args ws d ds h => unbound f args ws d ds (List.mem_cons_of_mem _ h)) hy hty
      (fun p h => hp p (List.mem_append_right _ h)) done
    have own := temp_full ho (fun p h => hp p (List.mem_append_left _ h))
      (fun x hn hw => keep x hn (hx.fills hw live))
    constructor
    · have both := combine own rest
      cases es with
      | cons z zs => cases e <;> simp only [nodeReleasesFrom] <;> exact both
      | nil =>
        cases e <;> simp only [nodeReleasesFrom] <;> try exact both
        apply scope_full
        intro x h
        have hxs := hx.accesses
        have hys := hy.accesses
        cases xs <;> cases ys <;> first | exact done x (enter x h) | contradiction
    · intro x machine old
      apply keep x machine
      apply preserves old
      intro z hz eq
      have isOwn := (killed ho hx htx movesOk hz eq).1
      exact Bool.noConfusion (machine.symm.trans (names x isOwn))


omit [DecidableEq Ty] in
private theorem end_or_earlier {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    x ∈ xs.dropLast ∨ xs.getLast? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases ys with
    | nil => exact .inr (by rw [List.mem_singleton.mp h]; rfl)
    | cons z zs =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl (.head _)
      exact (ih h).imp (fun hm => List.mem_cons_of_mem y hm) id

private theorem ordinary_of_release {a : AState Ty} {es : List (Ev Ty)}
    (hf : nodeFormed c a es = true) {pair : Loc Ty × Ty}
    (h : pair ∈ (nodeReleases c a es).1) : ∀ e ∈ es, Ordinary e := by
  unfold nodeFormed at hf
  simp only [Bool.and_eq_true, and_assoc] at hf
  intro e he ends
  rcases end_or_earlier he with hm | hl
  · have hnot := List.all_eq_true.mp hf.1 e hm
    simp [ends] at hnot
  have hn : (nodeReleases c a es).1.isEmpty = false := by
    cases hr : (nodeReleases c a es).1 <;> simp_all only [List.not_mem_nil, List.isEmpty_cons]
  have last := hf.2.1
  rw [hl] at last
  cases e <;> first | exact ⟨_, rfl⟩ | simp only [ends, hn] at last; contradiction

omit [DecidableEq Ty] in
private theorem own_names {prog : OwnProgram Ty} {b : Body Ty}
    (hn : namesFormed prog = true) (hb : b ∈ prog) :
    ∀ x, b.isOwn x = true → machineName x = false := by
  intro x h
  have hs := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b hb)).2
  unfold Body.isOwn Body.decl? at h
  obtain ⟨_, hd, _⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp h)
  obtain ⟨p, hp, _⟩ := Option.map_eq_some_iff.mp hd
  have hm : x ∈ (b.params ++ b.locals).map Prod.fst :=
    List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩
  simpa using List.all_eq_true.mp hs x (List.mem_append_left _ (List.mem_append_left _ hm))

end Occupancy

open Occupancy in
/-- STOR-3. The row leaves each listed value in place for cleanup. The
separate distinctness clause is not needed to establish presence. -/
theorem occupiedReleases_of_framesAgree (frames : FramesAgree) : OccupiedReleases := by
  intro C P Ty _ _ R m st f fn j hr inputs store evs ends rel n run pw hm
  obtain ⟨q, w⟩ := pw
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have real := realizes_of_runs hr
  obtain ⟨prem, ⟨strand, running⟩, point⟩ := hr
  obtain ⟨fn', j', hpoint, step⟩ := realizes_at real running
  rw [point] at hpoint
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpoint)
  have runs : R.runs m st f fn j := ⟨prem, ⟨strand, running⟩, point⟩
  unfold Realized.result at run
  rw [run] at step
  obtain ⟨ctx, a, node, atNode, acts, _⟩ := stepRealizes_ok step
  obtain ⟨b, hb, ha, hn, rfl⟩ := nodeAt?_some atNode
  have state := Realized.stateAt_of hb ha
  obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
  have nd : a.live.Nodup := by
    rw [(pass.atNode lt).before] at ha
    exact Option.some.inj (Option.some.inj ha) ▸ (pass.goodAt lt).1.liveNodup
  obtain ⟨l, t, hl, hq, _⟩ := releaseAt_running runs run hb hn state i q w hi
  have listed := List.mem_of_getElem? hl
  obtain ⟨_, formed, _, typed, _, rows, _, _, names, _⟩ := real
  have ord := ordinary_of_release (nodeFormed_of_programFormed formed atNode) listed
  have moves := inputs.2 m st f fn j runs b node hb hn ord store evs _ run
  have bodyMem := List.mem_of_getElem? hb
  have unbound : ∀ f args ws d ds, Ev.call f args ws (d :: ds) true ∉ node.evs := by
    intro f args ws d ds mem
    have check := (callsTyped_at typed hb (List.mem_of_getElem? hn) mem).1
    simp only [evTyped] at check
    split at check <;> simp at check
  let c := ctxAt R.tc (R.pr fn) b j
  have live := consumedNotReused_of_framesAgree frames C P Ty R m st f fn j runs a
  have matched : Matched c (R.val m f) m.store (rowStoreBefore R.code m st f) f.act (RowEvent.accesses evs)
      (nodeAccesses (keyWidths (R.val m f)) c a node.evs) [] := by
    unfold stepActs at acts
    exact ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp acts).1).2,
      nodeAccessesUnderRow atNode rows⟩
  have full := node_full c (R.val m f) m.store store f.act (own_names names bodyMem)
    a 0 node.evs (RowEvent.accesses evs) (present f.act m.store) nd (fun x hx => live x state hx)
    (running_event_not_rejected runs hb hn state) ord unbound matched
    (takes_of_fit (c := c) moves) (fun _ h => moved_parts run moves h) (run_present f.act run)
  exact full.1 l t listed q hq

end Kernel
