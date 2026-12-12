import Whitefoot.OwnProofs.Consequences

/-!
# Part L4, block G, part 4. Range and page lengths [REF-4]

The last formation resolves its base with the selections captured by
earlier bindings in the node. A re-slice is bounded by that selection,
and a page reads the descriptor of the place selected at that event.
-/

namespace Kernel

section
variable {Ty : Type} {v : Valuation}
  {st store : Store} {act : ActId} {c : Ctx Ty} {a : AState Ty} {rows : List RowEvent}

/-- A final selector acts on the selection of its prefix, including
when the leading referent step reads a binding made in this row. -/
private theorem resolve_final_step (step : Sel → StepR Ty → Option Sel) (b : Body Ty)
    (st : Store) (act : ActId) (refs : String → Option (Option Sel)) (p : RPlace Ty)
    (s : StepR Ty) (hs : s ≠ .deref) :
    resolvePlaceWith step b st act refs (p.extend [s]) =
      (resolvePlaceWith step b st act refs p).bind (fun x => step x s) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | refParam | constant | state => simp [resolvePlaceWith, RPlace.extend, List.foldl_append]
  | binding r =>
    cases steps with
    | nil => cases s <;> first | contradiction | rfl
    | cons x rest =>
      cases x <;> simp [resolvePlaceWith, RPlace.extend, List.foldl_append]
      split <;> rfl

/-- The reference left in the store matches the selection of the
last binding. Earlier bindings of the same name cannot supply it. -/
private theorem last_reference [DecidableEq Ty] {evs : List (Ev Ty)} {e : Ev Ty} {r : String}
    (held : boundRefsHeld c v st act a evs store (formedRefs c v st store act a evs rows) = true)
    (he : evs.getLast? = some e) (hr : e.boundRefs = [r]) :
    let pre := refsBefore c v st store act a (RowEvent.accesses rows) evs.dropLast
    ∃ h p sel, store.root? (.binding act r) = some h ∧ e.formedPlace c r = some p ∧
      formationBase c v st store act pre p = some sel ∧ h.selects sel = true := by
  let pre := refsBefore c v st store act a (RowEvent.accesses rows) evs.dropLast
  have hf : ((formedRefs c v st store act a evs rows).find? (·.name == r)).bind PendingRef.selection =
      (e.formedPlace c r).bind (formationBase c v st store act pre) := by
    simp [formedRefs, he, eventRefs, hr, pre]
  have mem : e ∈ evs := by
    obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp he
    simp
  simp only [boundRefsHeld, Bool.and_eq_true] at held
  have hx := List.all_eq_true.mp held.2 r (List.mem_flatMap.mpr ⟨e, mem, by simp [hr]⟩)
  cases hout : store.root? (.binding act r) with
  | none => simp [hout] at hx
  | some h =>
    cases ht : boundTargets c r a evs with
    | none => simp [hout, ht] at hx
    | some ls =>
      simp only [hout, ht, hf, Bool.and_eq_true] at hx
      have hs := hx.2
      cases hp : e.formedPlace c r with
      | none => simp [hp] at hs
      | some p =>
        cases hc : formationBase c v st store act pre p with
        | none => simp [hp, hc] at hs
        | some sel => exact ⟨h, p, sel, rfl, rfl, hc, by simpa [hp, hc] using hs⟩

private theorem held_elems {h : Held} {q : Place} {es : List Place}
    (hs : h.selects (.elems q es) = true) : h = .range q es := by
  cases h <;> simp [Held.selects] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rfl

private theorem formation_extend (c : Ctx Ty) (v : Valuation) (st store : Store) (act : ActId)
    (pre : RefPrefix Ty) (p : RPlace Ty) (s : StepR Ty) (hs : s ≠ .deref) :
    formationBase c v st store act pre (p.extend [s]) =
      (formationBase c v st store act pre p).bind (fun x => formationStep c.tc v store x s) :=
  resolve_final_step (formationStep c.tc v store) c.body st act
    pre.lookup p s hs

/-- A descriptor supplies one place per offset. On a re-slice the
checked upper bound ensures that taking from the suffix loses nothing. -/
private theorem range_length {pre : RefPrefix Ty} {p : RPlace Ty} {t : Ty}
    {lo hi : Sym} {h : Held} {sel : Sel}
    (he : formationBase c v st store act pre (p.extend [.range t lo hi]) = some sel)
    (hs : h.selects sel = true) :
    ∃ q es, h = .range q es ∧ es.length = v hi - v lo := by
  rw [formation_extend c v st store act pre p (.range t lo hi) (by simp)] at he
  cases hc : formationBase c v st store act pre p with
  | none => simp [hc] at he
  | some s =>
    rw [hc] at he
    change formationStep c.tc v store s (.range t lo hi) = some sel at he
    cases s with
    | one q =>
      simp only [formationStep] at he
      split at he
      · cases hd : descriptor store q with
        | none => simp [selStep, hd] at he
        | some w =>
          obtain ⟨n, head, cap⟩ := w
          simp only [selStep, hd, Option.map_some, Option.some.injEq] at he
          subst sel
          exact ⟨_, _, held_elems hs, by simp [slotPlaces, offsets]⟩
      · contradiction
    | elems q es =>
      by_cases hb : v hi ≤ es.length
      · simp [formationStep, Sel.len?, hb, selStep] at he
        subst sel
        refine ⟨_, _, held_elems hs, ?_⟩
        rw [List.length_take, List.length_drop]
        omega
      · simp [formationStep, Sel.len?, hb] at he

/-- The descriptor used to form a page also supplies the base's
length at formation, including on a partially filled final page. -/
private theorem page_length {pre : RefPrefix Ty} {p : RPlace Ty} {t : Ty}
    {k : Sym} {h : Held} {sel : Sel}
    (he : formationBase c v st store act pre (p.extend [.page t k]) = some sel)
    (hs : h.selects sel = true) :
    ∃ q es n, h = .range q es ∧ formationBase c v st store act pre p = some (.one q) ∧
      wordAt store q Layout.len = some n ∧
      es.length = min ((v k + 1) * c.tc.pageSize t) n - v k * c.tc.pageSize t := by
  rw [formation_extend c v st store act pre p (.page t k) (by simp)] at he
  cases hc : formationBase c v st store act pre p with
  | none => simp [hc] at he
  | some s =>
    rw [hc] at he
    change formationStep c.tc v store s (.page t k) = some sel at he
    cases s with
    | elems => contradiction
    | one q =>
      cases hd : descriptor store q with
      | none => simp [formationStep, selStep, hd] at he
      | some w =>
        obtain ⟨n, head, cap⟩ := w
        simp only [formationStep, selStep, hd, Option.map_some, Option.some.injEq] at he
        subst sel
        exact ⟨_, _, n, held_elems hs, rfl, (ov_desc_words hd).1, by simp [slotPlaces, offsets]⟩

end

/-- REF-4, lines 3 and 5, for the final formation of a realized row. -/
theorem rangeLenIsDifference : RangeLenIsDifference := by
  intro C P Ty _ _ R m st f fn j hr b node hb hn store evs ctl hres
  obtain ⟨s, hrun⟩ := hr.2.1
  obtain ⟨fn', j', hpt, hz⟩ := realizes_at (realizes_of_runs hr) hrun
  rw [hr.2.2] at hpt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpt)
  unfold Realized.result at hres
  rw [hres] at hz
  obtain ⟨c, a, node', hat, _, hl⟩ := stepRealizes_ok hz
  obtain ⟨b', hb', ha, hn', hc⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases Option.some.inj hb'
  rw [hn] at hn'
  cases Option.some.inj hn'
  subst c
  have held := (stepLeaves_parts hl).2.1
  constructor
  · intro r p lo hi hlast
    obtain ⟨h, base, sel, hout, hp, he, hs⟩ := last_reference held hlast (r := r) rfl
    cases ht : b.placeTy R.tc p with
    | none => simp [Ev.formedPlace, ht] at hp
    | some t =>
      simp [Ev.formedPlace, ht] at hp
      subst base
      obtain ⟨q, es, hh, hlen⟩ := range_length he hs
      exact ⟨q, es, by rw [hout, hh], hlen⟩
  · intro r p t k hlast
    obtain ⟨h, base, sel, hout, hp, he, hs⟩ := last_reference held hlast (r := r) rfl
    simp [Ev.formedPlace] at hp
    subst base
    obtain ⟨q, es, n, hh, hbase, hlen, hext⟩ := page_length he hs
    exact ⟨a, q, es, n, by simp [Realized.stateAt, Realized.analysis, hb, ha],
      by rw [hout, hh], hbase, hlen, hext⟩

end Kernel
