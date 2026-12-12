import Whitefoot.OwnProofs.Consequences

/-!
# Part L4, block G, part 4. Range and page lengths [REF-4]

`RangeLenIsDifference` relates the last formation to its written
reference. The range bound at that event uses `running_event_not_rejected`
with the preceding events as prefix. Pages use the descriptor's extent.
-/

namespace Kernel

section
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {v : Valuation}
  {st store : Store} {act : ActId} {c : Ctx Ty} {a : AState Ty}

/-- The last event both determines the written place and supplies a
location selecting the reference left in the output store. -/
private theorem last_reference {pre : List (Ev Ty)} {e : Ev Ty} {r : String} {p : RPlace Ty}
    (held : boundRefsHeld c v st act a (pre ++ [e]) store = true)
    (hr : r ∈ e.boundRefs) (hp : e.formedPlace c r = some p) :
    ∃ h ls sel, store.root? (.binding act r) = some h ∧
      boundTargets c r a (pre ++ [e]) = some ls ∧
      (∃ ts, h.targets = some ts ∧ ∃ l ∈ ls, locSelects c.tc v st act l ts h.base = true) ∧
      concretize c.tc v st act p = some sel ∧ h.selects sel = true := by
  have hf : formedAt c r (pre ++ [e]) = some p := by
    simp [formedAt, List.filter_append, hr, hp]
  have hx := List.all_eq_true.mp held r (List.mem_flatMap.mpr ⟨e, by simp, hr⟩)
  cases hout : store.root? (.binding act r) with
  | none => simp [hout] at hx
  | some h =>
    cases ht : boundTargets c r a (pre ++ [e]) with
    | none => simp [hout, ht] at hx
    | some ls =>
      simp only [hout, ht, hf, Bool.and_eq_true] at hx
      obtain ⟨hl, hs⟩ := hx
      cases he : resolvePlace c.tc c.body v st act p with
      | none => simp [he] at hs
      | some sel =>
        refine ⟨h, ls, sel, rfl, rfl, ?_, concretize_of_resolvePlace he, by simpa [he] using hs⟩
        cases hts : h.targets with
        | none => simp [hts] at hl
        | some ts =>
          simp only [hts, List.any_eq_true] at hl
          obtain ⟨l, hm, hh⟩ := hl
          simp only [locHolds, Bool.and_eq_true] at hh
          exact ⟨ts, rfl, l, hm, hh.1⟩

/-- Earlier bindings, including an earlier binding of the same variable,
are processed before looking up the final event's targets. -/
private theorem last_targets {pre : List (Ev Ty)} {e : Ev Ty} {r : String} {ls : List (Loc Ty)}
    (hr : r ∈ e.boundRefs)
    (hs : let s := pre.foldl (fun s x => (evStep c s x).1) a
          (evStep c s e).1 = s.bindRef r ls) :
    boundTargets c r a (pre ++ [e]) = some ls := by
  induction pre generalizing a with
  | nil =>
    have hn : (a.holders.filter (·.name != r)).find? (·.name == r) = none := by
      apply List.find?_eq_none.mpr
      intro x hx
      simpa using (List.mem_filter.mp hx).2
    change (evStep c a e).1 = a.bindRef r ls at hs
    simp [boundTargets, hr, hs, AState.bindRef, List.find?_append, hn]
  | cons x xs ih =>
    rw [List.cons_append, boundTargets, ih (a := (evStep c a x).1) hs]

omit [DecidableEq Ty] in
private theorem resolve_range (a : AState Ty) (p : RPlace Ty) (t : Ty) (lo hi : Sym) :
    resolve a (p.extend [.range t lo hi]) =
      (resolve a p).map (·.extend [.range t lo hi]) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | refParam | constant | state => rfl
  | binding r =>
    cases steps with
    | nil => rfl
    | cons s rest =>
      cases s <;> try rfl
      simp only [RPlace.extend, List.cons_append, resolve]
      split
      · rw [List.map_map]
        apply List.map_congr_left
        intro l _
        cases l <;> simp [Function.comp, Loc.extend, RPlace.extend]
      · rfl

omit [DecidableEq Ty] in
/-- The last step is written even when the leading referent step is
supplied by the holder. Its prefix is exactly the written base. -/
private theorem written_range (c : Ctx Ty) (p : RPlace Ty) (t : Ty) (lo hi : Sym) :
    ∃ d ss, writtenSteps c (p.extend [.range t lo hi]) = (d, ss ++ [.range t lo hi]) ∧
      d + ss.length = p.steps.length := by
  rcases p with ⟨root, steps⟩
  cases steps with
  | nil => cases root <;> exact ⟨0, [], rfl, rfl⟩
  | cons s rest =>
    cases hh : holderOf c ((⟨root, s :: rest⟩ : RPlace Ty).extend [.range t lo hi]) with
    | none => exact ⟨0, s :: rest, by rw [writtenSteps, hh]; rfl, Nat.zero_add _⟩
    | some _ => exact ⟨1, rest, by rw [writtenSteps, hh]; rfl, by simp [Nat.add_comm]⟩

omit [DecidableEq Ty] in
/-- REF-4 checks the resolved base of a path. A cover has no exact path
below its anchor, so the check asks about the written base instead. -/
private theorem range_bound {p : RPlace Ty} {t : Ty} {lo hi : Sym}
    (h : rangeRejection c a (p.extend [.range t lo hi]) = none)
    (l : Loc Ty) (hl : l ∈ resolve a p) :
    c.proves (.leLen hi (match l with | .path q => q | .cover .. => p)) = true := by
  obtain ⟨d, ss, hw, hd⟩ := written_range c p t lo hi
  have hstep : (ss ++ [.range t lo hi])[ss.length]? = some (.range t lo hi) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  have hbase : (p.extend [.range t lo hi]).take (d + ss.length) = p := by
    rw [hd]
    simp [RPlace.extend, RPlace.take]
  unfold rangeRejection at h
  simp only [hw] at h
  have he := List.findSome?_eq_none_iff.mp h ss.length (List.mem_range.mpr (by simp))
  simp only [hstep, hbase] at he
  cases hk : c.tc.rangeKind t with
  | none => simp [hk] at he
  | some _ =>
    simp only [hk] at he
    split at he
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      have hb := List.all_eq_true.mp ok.2 l hl
      cases l <;> exact hb
    · contradiction

private theorem accepted_range {r : String} {p : RPlace Ty} {lo hi : Sym}
    (h : (evStep c a (.formRange r p lo hi)).2 = []) :
    ∃ t, c.body.placeTy c.tc p = some t ∧
      (evStep c a (.formRange r p lo hi)).1 = a.bindRef r (resolve a (p.extend [.range t lo hi])) ∧
      rangeRejection c a (p.extend [.range t lo hi]) = none := by
  cases ht : c.body.placeTy c.tc p with
  | none => simp [evStep, formRange, ht] at h
  | some t =>
    cases hf : formationRejection c a (p.extend [.range t lo hi]) with
    | some _ => simp [evStep, formRange, ht, formRef, hf] at h
    | none =>
      refine ⟨t, rfl, by simp [evStep, formRange, ht, formRef, hf], ?_⟩
      unfold formationRejection at hf
      split at hf <;> try contradiction
      split at hf <;> try contradiction
      split at hf <;> try contradiction
      split at hf <;> first | contradiction | assumption

omit [DecidableEq Ty] in
private theorem selects_path {h : Held} {ts : List Place} {p : RPlace Ty}
    (ht : h.targets = some ts) (hl : locSelects tc v st act (.path p) ts h.base = true) :
    ∃ sel, concretize tc v st act p = some sel ∧ h.selects sel = true := by
  cases hc : concretize tc v st act p with
  | none => simp [locSelects, hc] at hl
  | some sel =>
    refine ⟨sel, rfl, ?_⟩
    cases h <;> cases sel <;> simp_all [Held.targets, locSelects, Held.base, Held.selects]

private theorem held_elems {h : Held} {q : Place} {es : List Place}
    (hs : h.selects (.elems q es) = true) : h = .range q es := by
  cases h <;> simp [Held.selects] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rfl

/-- A descriptor supplies one place per offset. On a re-slice the
checked upper bound ensures that taking from the suffix loses nothing. -/
private theorem range_length {p : RPlace Ty} {t : Ty} {lo hi : Sym} {h : Held} {sel : Sel}
    (hb : (Query.leLen hi p).holds tc v st act = true)
    (he : concretize tc v st act (p.extend [.range t lo hi]) = some sel)
    (hs : h.selects sel = true) :
    ∃ q es, h = .range q es ∧ es.length = v hi - v lo := by
  simp only [RPlace.extend, ov_conc_snoc] at he
  cases hc : concretize tc v st act p with
  | none => simp [hc, ovStep] at he
  | some s =>
    rw [hc, ov_step_some] at he
    cases s with
    | one q =>
      cases hd : descriptor st q with
      | none => simp [selStep, hd] at he
      | some w =>
        obtain ⟨n, head, cap⟩ := w
        simp only [selStep, hd, Option.map_some, Option.some.injEq] at he
        subst sel
        exact ⟨_, _, held_elems hs, by simp [slotPlaces, offsets]⟩
    | elems q es =>
      obtain ⟨n, hn, hle⟩ := ov_leLen hb
      simp only [hc, ovLen, Option.some.injEq] at hn
      simp only [selStep, Option.some.injEq] at he
      subst sel
      refine ⟨_, _, held_elems hs, ?_⟩
      rw [List.length_take, List.length_drop]
      omega

/-- The descriptor used to form a page also supplies the length of the
written base at formation, including on a partially filled final page. -/
private theorem page_length {p : RPlace Ty} {t : Ty} {k : Sym} {h : Held} {sel : Sel}
    (he : concretize tc v st act (p.extend [.page t k]) = some sel)
    (hs : h.selects sel = true) :
    ∃ q es n, h = .range q es ∧ lenOf tc v st act p = some n ∧
      es.length = min ((v k + 1) * tc.pageSize t) n - v k * tc.pageSize t := by
  simp only [RPlace.extend, ov_conc_snoc] at he
  cases hc : concretize tc v st act p with
  | none => simp [hc, ovStep] at he
  | some s =>
    rw [hc, ov_step_some] at he
    cases s with
    | elems => contradiction
    | one q =>
      cases hd : descriptor st q with
      | none => simp [selStep, hd] at he
      | some w =>
        obtain ⟨n, head, cap⟩ := w
        simp only [selStep, hd, Option.map_some, Option.some.injEq] at he
        subst sel
        refine ⟨_, _, n, held_elems hs, ?_, by simp [slotPlaces, offsets]⟩
        simp only [lenOf, hc]
        exact (ov_desc_words hd).1

/-- Pair each checked bound with the selection of the same base. The
written selection is needed for a cover even if its anchor is a range. -/
private theorem final_range {pre : List (Ev Ty)} {r : String} {p : RPlace Ty} {lo hi : Sym}
    (held : boundRefsHeld c v st act a (pre ++ [.formRange r p lo hi]) store = true)
    (ok : (evStep c (pre.foldl (fun s x => (evStep c s x).1) a) (.formRange r p lo hi)).2 = [])
    (facts : ∀ x, c.proves x = true → x.holds c.tc v st act = true) :
    ∃ q es, store.root? (.binding act r) = some (.range q es) ∧ es.length = v hi - v lo := by
  let s := pre.foldl (fun s x => (evStep c s x).1) a
  obtain ⟨t, ht, hstep, hcheck⟩ := accepted_range ok
  have hr : r ∈ (Ev.formRange r p lo hi).boundRefs := by simp [Ev.boundRefs]
  have hp : (Ev.formRange r p lo hi).formedPlace c r = some (p.extend [.range t lo hi]) := by
    simp [Ev.formedPlace, ht]
  obtain ⟨h, ls, sel, hout, hls, ⟨ts, hts, l, hl, hw⟩, he, hs⟩ := last_reference held hr hp
  have htargets : boundTargets c r a (pre ++ [.formRange r p lo hi]) =
      some (resolve s (p.extend [.range t lo hi])) := last_targets hr hstep
  rw [resolve_range, hls] at htargets
  rw [Option.some.inj htargets] at hl
  obtain ⟨base, hm, rfl⟩ := List.mem_map.mp hl
  have hb := facts _ (range_bound hcheck base hm)
  rw [hout]
  cases base with
  | path q =>
    obtain ⟨actual, ha, hs'⟩ := selects_path hts hw
    obtain ⟨b, es, hh, hhLen⟩ := range_length hb ha hs'
    exact ⟨b, es, congrArg some hh, hhLen⟩
  | cover =>
    obtain ⟨b, es, hh, hhLen⟩ := range_length hb he hs
    exact ⟨b, es, congrArg some hh, hhLen⟩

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
    obtain ⟨pre, he⟩ := List.getLast?_eq_some_iff.mp hlast
    have ok := running_event_not_rejected hr hb hn (Realized.stateAt_of hb ha)
      pre (.formRange r p lo hi) [] he
    rw [he] at held
    exact final_range held ok (ov_premises hr).2
  · intro r p t k hlast
    obtain ⟨pre, he⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [he] at held
    obtain ⟨h, _, sel, hout, _, _, hsel, hs⟩ := last_reference held
      (r := r) (p := p.extend [.page t k]) (by simp [Ev.boundRefs]) (by simp [Ev.formedPlace])
    obtain ⟨q, es, n, hh, hlen, hext⟩ := page_length hsel hs
    exact ⟨q, es, n, by rw [hout, hh], hlen, hext⟩

end Kernel
