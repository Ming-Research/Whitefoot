module

public import Whitefoot.OwnProofs.Consequences

/-!
# Part L4, block G, part 4. Range and page lengths [REF-4]

The last formation resolves its base with the selections captured by
earlier bindings in the node. A re-slice is bounded by that selection,
and a page reads the descriptor of the place selected at that event.
-/

@[expose] public section


namespace Kernel

section
variable {Ty : Type} {v : Valuation}
  {st store : Store} {act : ActId} {c : Ctx Ty} {a : AState Ty}

/-- Earlier writes cannot satisfy the final capture's store check. -/
private theorem last_held [DecidableEq Ty] {tc : TypeCells Ty} {bs : List (RefCapture Ty)}
    {cap : RefCapture Ty} (held : boundRefsHeld tc v st act store (bs ++ [cap]) = true) :
    ∃ h now sel reads, store.root? (.binding act cap.name) = some h ∧
      cap.formed = some (now, sel, reads) ∧ h.selects sel = true := by
  induction bs with
  | cons b bs ih =>
    rw [List.cons_append, boundRefsHeld] at held
    exact ih (Bool.and_eq_true_iff.mp held).2
  | nil =>
    rw [List.nil_append, boundRefsHeld] at held
    have ok := (Bool.and_eq_true_iff.mp held).1
    cases hf : cap.formed with
    | none => simp [hf] at ok
    | some w =>
      obtain ⟨now, sel, reads⟩ := w
      cases hx : store.root? (.binding act cap.name) with
      | none => simp [hf, hx] at ok
      | some h =>
        simp [hf, hx] at ok
        exact ⟨h, now, sel, reads, rfl, rfl, ok.1⟩

/-- The last binding resolves its source against earlier captures and
the descriptor store just before this event. -/
private theorem last_reference [DecidableEq Ty] {evs : List (Ev Ty)} {e : Ev Ty} {r : String}
    {before : Nat → Option Store}
    (held : boundRefsHeld c.tc v st act store (nodeCaptures c v act before a evs) = true)
    (he : evs.getLast? = some e) (hr : e.boundRefs = [r]) :
    let pre := capturesThrough c v act before a evs.dropLast
    ∃ h p now sel, store.root? (.binding act r) = some h ∧ e.formedPlace c r = some p ∧
      before pre.accesses = some now ∧ resolveFormation c v now act pre.refs p = some sel ∧
      h.selects sel = true := by
  obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp he
  let pre := capturesThrough c v act before a xs
  let targets := (((evStep c pre.input e).1.holders.find? (·.name == r)).map (·.targets)).getD []
  let cap : RefCapture Ty := ⟨r, targets, captureSelection c v act pre (before pre.accesses) e r,
    captureSelectors c v act pre (before pre.accesses) e r⟩
  have eq : nodeCaptures c v act before a (xs ++ [e]) = pre.rev.reverse ++ [cap] := by
    simp [nodeCaptures, cap, targets, pre, capturesThrough, List.foldl_append, captureEvent, hr]
  rw [eq] at held
  obtain ⟨h, now, sel, reads, hout, formed, hs⟩ := last_held held
  change captureSelection c v act pre (before pre.accesses) e r = some (now, sel, reads) at formed
  unfold captureSelection at formed
  obtain ⟨s, hb, formed⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨p, hp, formed⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨sel', hr', formed⟩ := Option.bind_eq_some_iff.mp formed
  obtain ⟨rs, _, formed⟩ := Option.bind_eq_some_iff.mp formed
  have same : (s, sel', rs) = (now, sel, reads) := Option.some.inj formed
  cases same
  rw [show (xs ++ [e]).dropLast = xs by simp]
  exact ⟨h, p, _, _, hout, hp, hb, hr', hs⟩

private theorem held_elems {h : Held} {q : RunBase} {es : List Place}
    (hs : h.selects (.elems q es) = true) : h = .range q es h.selectors := by
  cases h <;> simp [Held.selects] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rfl

private theorem formation_extend (c : Ctx Ty) (v : Valuation) (st : Store) (act : ActId)
    (refs : List (String × Option Sel)) (p : RPlace Ty) (s : StepR Ty) (hs : s ≠ .deref) :
    resolveFormation c v st act refs (p.extend [s]) =
      (resolveFormation c v st act refs p).bind (fun x => formationStep c.tc v st x s) :=
  resolve_final_step (formationStep c.tc v st) c.body st act
    refs p s hs

/-- A descriptor supplies one place per offset. On a re-slice the
checked upper bound ensures that taking from the suffix loses nothing. -/
private theorem range_length {refs : List (String × Option Sel)} {p : RPlace Ty} {t : Ty}
    {lo hi : Sym} {h : Held} {sel : Sel}
    (he : resolveFormation c v st act refs (p.extend [.range t lo hi]) = some sel)
    (hs : h.selects sel = true) :
    ∃ q es, h = .range q es h.selectors ∧ es.length = v hi - v lo := by
  rw [formation_extend c v st act refs p (.range t lo hi) (by simp)] at he
  cases hc : resolveFormation c v st act refs p with
  | none => simp [hc] at he
  | some s =>
    rw [hc] at he
    change formationStep c.tc v st s (.range t lo hi) = some sel at he
    unfold formationStep at he
    split at he
    · rename_i ok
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
        have hb : v hi ≤ es.length := by
          simpa [Sel.stepBound, Sel.len?] using (Bool.and_eq_true_iff.mp ok).1
        simp only [selStep] at he
        split at he
        · cases he
        cases he
        refine ⟨_, _, held_elems hs, ?_⟩
        rw [List.length_take, List.length_drop]
        omega
    · contradiction

/-- The descriptor used to form a page also supplies the base's
length at formation, including on a partially filled final page. -/
private theorem page_length {refs : List (String × Option Sel)} {p : RPlace Ty} {t : Ty}
    {k : Sym} {h : Held} {sel : Sel}
    (he : resolveFormation c v st act refs (p.extend [.page t k]) = some sel)
    (hs : h.selects sel = true) :
    ∃ q es n, h = .range q es h.selectors ∧ resolveFormation c v st act refs p = some (.one q) ∧
      wordAt st q Layout.len = some n ∧
      es.length = min ((v k + 1) * c.tc.pageSize t) n - v k * c.tc.pageSize t := by
  rw [formation_extend c v st act refs p (.page t k) (by simp)] at he
  cases hc : resolveFormation c v st act refs p with
  | none => simp [hc] at he
  | some s =>
    rw [hc] at he
    change formationStep c.tc v st s (.page t k) = some sel at he
    unfold formationStep at he
    split at he
    case isFalse => contradiction
    cases s with
    | elems => contradiction
    | one q =>
      cases hd : descriptor st q with
      | none => simp [selStep, hd] at he
      | some w =>
        obtain ⟨n, head, cap⟩ := w
        simp only [selStep, hd, Option.map_some, Option.some.injEq] at he
        subst sel
        exact ⟨_, _, n, held_elems hs, rfl, (ov_desc_words hd).1, by simp [slotPlaces, offsets]⟩

/-- Slots selected up to an earlier offset start those up to a later one. -/
private theorem slotPlaces_prefix (sub : Subscript) (q : Place) (head cap lo : Nat) {hi hi' : Nat} (h : hi ≤ hi') :
    slotPlaces sub q head cap (offsets lo hi) <+: slotPlaces sub q head cap (offsets lo hi') := by
  obtain ⟨d, hd⟩ := Nat.le.dest (show hi - lo ≤ hi' - lo by omega)
  unfold slotPlaces offsets
  rw [← hd, List.range_add, List.map_append, List.map_append]
  exact List.prefix_append _ _

/-- The question that keeps a page reference after a call (`Query.pageFilled`)
is enough. Let `held` hold the nonempty extent that page `k` had in `st`, and
let the question hold in a later store `st'` whose storage has the same `head`
and `cap`. Then `k` is still below the page count, and the captured elements
start the page selected there [REF-4, OP-10]. -/
theorem page_stays_filled [DecidableEq Ty] {tc : TypeCells Ty} {st' : Store} {t : Ty} {k : Sym}
    {held b : RPlace Ty} {q : Place} {es : List Place} {n n' head cap : Nat}
    (captured : selStep tc v st (.one q) (.page t k) = some (.elems (q.run.advance (v k * tc.pageSize t)) es)) (ne : es ≠ [])
    (before : descriptor st q = some (n, head, cap)) (after : descriptor st' q = some (n', head, cap))
    (window : concretize tc v st' act b = some (.one q))
    (holds : concretize tc v st' act held = some (.elems (q.run.advance (v k * tc.pageSize t)) es))
    (filled : (Query.pageFilled t k (.whole held) b).holds tc v st' act = true) :
    Sel.pageBound tc st' t (v k) (.one q) = true ∧
      ∃ now, selStep tc v st' (.one q) (.page t k) = some (.elems (q.run.advance (v k * tc.pageSize t)) now) ∧ es <+: now := by
  simp only [selStep, before, Option.map_some, Option.some.injEq, Sel.elems.injEq, true_and] at captured
  have next : (v k + 1) * tc.pageSize t = v k * tc.pageSize t + tc.pageSize t := Nat.succ_mul _ _
  have len : es.length = min ((v k + 1) * tc.pageSize t) n - v k * tc.pageSize t := by
    simp [← captured, slotPlaces, offsets]
  have pos : 0 < es.length := List.length_pos_iff.mpr ne
  have page : es.isPrefixOf (slotPlaces (tc.subscript t) q head cap
      (offsets (v k * tc.pageSize t) (v k * tc.pageSize t + tc.pageSize t))) = true := by
    rw [List.isPrefixOf_iff_prefix, ← captured]
    exact slotPlaces_prefix _ _ _ _ _ (by omega)
  have nonempty : es.isEmpty = false := by simpa using ne
  have reach : v k * tc.pageSize t + es.length ≤ n' := by
    simpa [Query.holds, window, holds, after, page, nonempty, RunBase.advance, Place.run] using filled
  constructor
  · have size : 0 < tc.pageSize t := by omega
    have count : v k < pageCount (tc.pageSize t) n' := by
      unfold pageCount
      apply (Nat.le_div_iff_mul_le size).mpr
      change (v k + 1) * tc.pageSize t ≤ n' + tc.pageSize t - 1
      omega
    simp [Sel.pageBound, (ov_desc_words after).1, size, count]
  · refine ⟨slotPlaces (tc.subscript t) q head cap
      (offsets (v k * tc.pageSize t) (min ((v k + 1) * tc.pageSize t) n')),
      by simp only [selStep, after, Option.map_some], ?_⟩
    have short : es = slotPlaces (tc.subscript t) q head cap
        (offsets (v k * tc.pageSize t) (v k * tc.pageSize t + es.length)) := by
      have stop : offsets (v k * tc.pageSize t) (min ((v k + 1) * tc.pageSize t) n) =
          offsets (v k * tc.pageSize t) (v k * tc.pageSize t + es.length) := by
        unfold offsets
        rw [len, Nat.add_sub_cancel_left]
      rw [← stop]
      exact captured.symm
    rw [short]
    exact slotPlaces_prefix _ _ _ _ _ (by omega)

end

/-- REF-4, lines 3 and 5, for the final formation of a realized row. -/
theorem SeqRun.rangeLenIsDifference : SeqRun.RangeLenIsDifference := by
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
  have held := (stepLeaves_parts hl).boundRefsHeld
  constructor
  · intro r p lo hi hlast
    obtain ⟨h, base, now, sel, hout, hp, _, he, hs⟩ := last_reference held hlast (r := r) rfl
    cases ht : b.placeTy R.tc p with
    | none => simp [Ev.formedPlace, ht] at hp
    | some t =>
      simp [Ev.formedPlace, ht] at hp
      subst base
      obtain ⟨q, es, hh, hlen⟩ := range_length he hs
      exact ⟨q, es, h.selectors, hout.trans (congrArg some hh), hlen⟩
  · intro r p t k hlast
    obtain ⟨h, base, now, sel, hout, hp, hbefore, he, hs⟩ := last_reference held hlast (r := r) rfl
    simp [Ev.formedPlace] at hp
    subst base
    obtain ⟨q, es, n, hh, hbase, hlen, hext⟩ := page_length he hs
    refine ⟨q, es, n, h.selectors, hout.trans (congrArg some hh), ?_, hext⟩
    rw [Realized.stateAt_of (R := R) hb ha]
    simp [pageBaseLen, ctxAt, hbefore, hbase, hlen]

end Kernel
