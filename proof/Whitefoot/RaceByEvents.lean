module

public import Whitefoot.HappensBefore

/-!
# Races read by events

`races` (`Execution.lean`) reads a trace by its indices: for each event, the
pass of `reachFrom` over every later index. `racesE` reads the same trace as
a list of events and follows happens-before from an event only where a later
event conflicts with it, which a walk over every execution of a program can
afford at each of its ends. Two facts connect them with `Race`:

- `racesE_of_races`: the check by events misses no race `races` finds, so a
  trace on which `racesE` is false has no race;
- `race_of_prefix`: a race of a trace is a race of every trace that extends
  it, since happens-before between two events reads only the events up to
  the later one.

Nothing here formalizes a sentence of the specification: it is proof
machinery over L1's traces, which part L14's first case uses for its safety.
-/

@[expose] public section


namespace Kernel

/-- Whether one of the five orders puts event `a` before a later event `b`
of one trace: `direct`, read by events instead of indices. -/
def directE (a b : Event) : Bool :=
  a.strand == b.strand ||
    (match a.kind with
     | .start c => b.strand == c
     | _ => false) ||
    (match b.kind with
     | .join c => a.strand == c
     | _ => false) ||
    (a.shared && b.shared) ||
    (match a.kind, b.kind with
     | .atomicEnd o, .atomicEffect o' _ => o == o'
     | .handleEnd o, .endOfLife o' _ => o == o'
     | _, _ => false)

/-- Whether two events are conflicting accesses: `conflict`, read by events. -/
def conflictE (a b : Event) : Bool :=
  match a.kind, b.kind with
  | .access x, .access y => a.strand != b.strand && x.overlaps y && (x.writes || y.writes)
  | _, _ => false

/-- For each later event in order, whether `a` happens before it, `seen`
holding the later events found so far that `a` happens before. -/
def reachE (a : Event) : List Event → List Event → List Bool
  | _, [] => []
  | seen, e :: es =>
    let hit := directE a e || seen.any (directE · e)
    hit :: reachE a (if hit then e :: seen else seen) es

/-- Whether a later event, with whether `a` happens before it, conflicts with
`a` unordered. -/
def racesWith (a : Event) (eh : Event × Bool) : Bool :=
  conflictE a eh.1 && !eh.2

/-- Whether a trace has a race, the happens-before of an event computed only
where a later event conflicts with it. -/
def racesE : List Event → Bool
  | [] => false
  | a :: rest =>
    (rest.any (conflictE a) && (rest.zip (reachE a [] rest)).any (racesWith a)) || racesE rest

/-! ## `races` by its indices -/

theorem races_elim {t : Array Event} (h : races t = true) :
    ∃ i j, i < j ∧ j < t.size ∧ conflict t i j = true ∧
      ¬ Relation.TransGen (fun a b => direct t a b = true) i j := by
  unfold races at h
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, _, j, hj, ⟨hij, hc⟩, hr⟩ := h
  refine ⟨i, j, hij, hj, hc, fun htg => ?_⟩
  rw [(reachFrom_iff t i j).2 htg] at hr
  simp at hr

theorem races_intro {t : Array Event} {i j : Nat} (hij : i < j) (hj : j < t.size)
    (hc : conflict t i j = true)
    (hn : ¬ Relation.TransGen (fun a b => direct t a b = true) i j) : races t = true := by
  unfold races
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨i, by omega, j, hj, ⟨hij, hc⟩, ?_⟩
  cases hr : (reachFrom t i)[j]! with
  | false => rfl
  | true => exact absurd ((reachFrom_iff t i j).1 hr) hn

/-! ## The orders and conflicts read only their two events -/

theorem direct_eq_directE {t : Array Event} {i j : Nat} {a b : Event}
    (hi : t[i]? = some a) (hj : t[j]? = some b) (hlt : i < j) :
    direct t i j = directE a b := by
  have e : direct t i j = (decide (i < j) && directE a b) := by
    unfold direct
    rw [hi, hj]
    all_goals rfl
  rw [e]
  simp [hlt]

theorem conflict_eq_conflictE {t : Array Event} {i j : Nat} {a b : Event}
    (hi : t[i]? = some a) (hj : t[j]? = some b) : conflict t i j = conflictE a b := by
  unfold conflict
  rw [hi, hj]
  rcases a with ⟨s, k, o, h⟩
  rcases b with ⟨s', k', o', h'⟩
  cases k <;> first | rfl | (cases k' <;> rfl)

theorem direct_congr {t t' : Array Event} {i j : Nat} (hi : t'[i]? = t[i]?)
    (hj : t'[j]? = t[j]?) : direct t' i j = direct t i j := by
  unfold direct
  rw [hi, hj]

theorem conflict_congr {t t' : Array Event} {i j : Nat} (hi : t'[i]? = t[i]?)
    (hj : t'[j]? = t[j]?) : conflict t' i j = conflict t i j := by
  unfold conflict
  rw [hi, hj]

/-! ## The check by events misses no race -/

theorem reachE_cons (a e : Event) (seen es : List Event) :
    reachE a seen (e :: es) =
      (directE a e || seen.any (directE · e)) ::
        reachE a (if (directE a e || seen.any (directE · e)) then e :: seen else seen) es :=
  rfl

/-- The step of `reachE` at the event `p`: when `a`, event `i`, or an event
`seen` holds comes directly before it, a chain of the five orders leads from
`i` to `p`. -/
theorem reachE_hit {t : Array Event} {i p : Nat} {a e : Event} {seen : List Event}
    (ha : t[i]? = some a) (he : t[p]? = some e) (hip : i < p)
    (hseen : ∀ x ∈ seen, ∃ k, i < k ∧ k < p ∧ t[k]? = some x ∧
      Relation.TransGen (fun a b => direct t a b = true) i k)
    (hit : (directE a e || seen.any (directE · e)) = true) :
    Relation.TransGen (fun a b => direct t a b = true) i p := by
  rw [Bool.or_eq_true] at hit
  rcases hit with h | h
  · exact .single ((direct_eq_directE ha he hip).trans h)
  · rw [List.any_eq_true] at h
    obtain ⟨x, hx, hxe⟩ := h
    obtain ⟨k, _, hkp, hk, hch⟩ := hseen x hx
    exact .tail hch ((direct_eq_directE hk he hkp).trans hxe)

/-- Over the events from `p` on, `reachE` from `a`, event `i`, finds every
later event that conflicts with `a` and that `i` does not happen before,
when each event `seen` holds is an earlier one that `i` happens before. -/
theorem reachE_any {t : Array Event} {i : Nat} {a : Event} (ha : t[i]? = some a) :
    ∀ (es : List Event) (p : Nat) (seen : List Event),
      t.toList.drop p = es → i < p →
      (∀ x ∈ seen, ∃ k, i < k ∧ k < p ∧ t[k]? = some x ∧
        Relation.TransGen (fun a b => direct t a b = true) i k) →
      ∀ (j : Nat) (b : Event), p ≤ j → t[j]? = some b → conflictE a b = true →
        ¬ Relation.TransGen (fun a b => direct t a b = true) i j →
        (es.zip (reachE a seen es)).any (racesWith a) = true := by
  intro es
  induction es with
  | nil =>
    intro p seen hdrop _ _ j b hpj hj _ _
    have h : (t.toList.drop p)[j - p]? = some b := by
      rw [List.getElem?_drop, show p + (j - p) = j by omega, Array.getElem?_toList]
      exact hj
    rw [hdrop] at h
    simp at h
  | cons e es ih =>
    intro p seen hdrop hip hseen j b hpj hj hc hnot
    have he : t[p]? = some e := by
      have h : (t.toList.drop p)[0]? = some e := by
        simp only [hdrop, List.getElem?_cons_zero]
      rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList] at h
      exact h
    have hrest : t.toList.drop (p + 1) = es := by
      rw [← List.drop_drop, hdrop]
      all_goals rfl
    rw [reachE_cons]
    generalize hh : (directE a e || seen.any (directE · e)) = hit
    rw [List.zip_cons_cons, List.any_cons]
    rcases Nat.eq_or_lt_of_le hpj with hjp | hjp
    · subst hjp
      have hb : b = e := Option.some.inj (hj.symm.trans he)
      rw [hb] at hc
      cases hit with
      | false => simp [racesWith, hc]
      | true => exact absurd (reachE_hit ha he hip hseen hh) hnot
    · have hseen' : ∀ x ∈ (if hit then e :: seen else seen), ∃ k, i < k ∧ k < p + 1 ∧
          t[k]? = some x ∧ Relation.TransGen (fun a b => direct t a b = true) i k := by
        intro x hx
        cases hit with
        | false =>
          simp at hx
          obtain ⟨k, h1, h2, h3, h4⟩ := hseen x hx
          exact ⟨k, h1, by omega, h3, h4⟩
        | true =>
          simp at hx
          rcases hx with hx | hx
          · rw [hx]
            exact ⟨p, hip, by omega, he, reachE_hit ha he hip hseen hh⟩
          · obtain ⟨k, h1, h2, h3, h4⟩ := hseen x hx
            exact ⟨k, h1, by omega, h3, h4⟩
      rw [Bool.or_eq_true]
      exact Or.inr (ih (p + 1) _ hrest (by omega) hseen' j b (by omega) hj hc hnot)

/-- `racesE` of a suffix of a trace finds no race the whole trace's lacks. -/
theorem racesE_drop : ∀ (n : Nat) (l : List Event), racesE (l.drop n) = true → racesE l = true
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, _ :: l, h => by
    have h' : racesE l = true := racesE_drop n l h
    simp only [racesE, h', Bool.or_true]

/-- The check by events misses no race: where `races` finds one, `racesE`
does too. -/
theorem racesE_of_races {t : Array Event} (h : races t = true) : racesE t.toList = true := by
  obtain ⟨i, j, hij, hj, hc, hnot⟩ := races_elim h
  obtain ⟨a, ha⟩ : ∃ a, t[i]? = some a := ⟨_, Array.getElem?_eq_getElem (Nat.lt_trans hij hj)⟩
  obtain ⟨b, hb⟩ : ∃ b, t[j]? = some b := ⟨_, Array.getElem?_eq_getElem hj⟩
  have hcE : conflictE a b = true := (conflict_eq_conflictE ha hb).symm.trans hc
  have hal : t.toList[i]? = some a := by rw [Array.getElem?_toList]; exact ha
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hal
  apply racesE_drop i
  rw [List.drop_eq_getElem_cons hlt, hget]
  simp only [racesE, Bool.or_eq_true, Bool.and_eq_true]
  left
  refine ⟨?_, reachE_any ha _ (i + 1) [] rfl (by omega) (by simp) j b (by omega) hb hcE hnot⟩
  have hmem : (t.toList.drop (i + 1))[j - (i + 1)]? = some b := by
    rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega, Array.getElem?_toList]
    exact hb
  rw [List.any_eq_true]
  exact ⟨b, List.mem_of_getElem? hmem, hcE⟩

/-! ## A race of a prefix is a race of the longer trace -/

theorem getElem?_of_prefix {t t' : Array Event} (hp : t.toList <+: t'.toList) {k : Nat}
    (hk : k < t.size) : t'[k]? = t[k]? := by
  obtain ⟨u, hu⟩ := hp
  rw [← Array.getElem?_toList, ← hu, List.getElem?_append_left (by simpa using hk),
    Array.getElem?_toList]

/-- A chain of the five orders in a longer trace to an event of a prefix is a
chain in the prefix: every link runs forward, so it stays below its end. -/
theorem transGen_of_prefix {t t' : Array Event} (hp : t.toList <+: t'.toList) {i k : Nat}
    (h : Relation.TransGen (fun a b => direct t' a b = true) i k) :
    k < t.size → Relation.TransGen (fun a b => direct t a b = true) i k := by
  induction h with
  | @single b hd =>
    intro hk
    have hlt := (direct_lt hd).1
    exact .single
      ((direct_congr (getElem?_of_prefix hp (by omega)) (getElem?_of_prefix hp hk)).symm.trans hd)
  | @tail b c _ hd ih =>
    intro hk
    have hlt := (direct_lt hd).1
    exact .tail (ih (by omega))
      ((direct_congr (getElem?_of_prefix hp (by omega)) (getElem?_of_prefix hp hk)).symm.trans hd)

/-- A race of a trace is a race of every trace that extends it. -/
theorem race_of_prefix {t t' : Array Event} (h : Race t) (hp : t.toList <+: t'.toList) :
    Race t' := by
  obtain ⟨i, j, hij, hj, hc, hnot⟩ := races_elim h
  have hsize : t.size ≤ t'.size := by
    have := hp.length_le
    simpa using this
  have e : conflict t' i j = conflict t i j :=
    conflict_congr (getElem?_of_prefix hp (by omega)) (getElem?_of_prefix hp hj)
  exact races_intro hij (by omega) (e.trans hc) (fun htg => hnot (transGen_of_prefix hp htg hj))

/-- A chain of the five orders in a trace is one in every trace that extends
it: each link names two events of the trace. -/
theorem transGen_of_extension {t t' : Array Event} (hp : t.toList <+: t'.toList) {i k : Nat}
    (h : Relation.TransGen (fun a b => direct t a b = true) i k) :
    Relation.TransGen (fun a b => direct t' a b = true) i k := by
  induction h with
  | @single b hd =>
    have hl := direct_lt hd
    exact .single
      ((direct_congr (getElem?_of_prefix hp (by omega)) (getElem?_of_prefix hp hl.2)).trans hd)
  | @tail b c _ hd ih =>
    have hl := direct_lt hd
    exact .tail ih
      ((direct_congr (getElem?_of_prefix hp (by omega)) (getElem?_of_prefix hp hl.2)).trans hd)

/-- A trace with one more event that is no access, such as the host's
termination, has a race only where the trace has one. -/
theorem race_of_push {t : Array Event} {e : Event} (h : Race (t.push e))
    (he : ∀ x, e.kind ≠ .access x) : Race t := by
  obtain ⟨i, j, hij, hj, hc, hnot⟩ := races_elim h
  have pre : t.toList <+: (t.push e).toList := by
    rw [Array.toList_push]
    exact List.prefix_append _ _
  have hjt : j < t.size := by
    rw [Array.size_push] at hj
    refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) fun eq => ?_
    subst eq
    have hl : (t.push e)[t.size]? = some e := by simp
    cases hi : (t.push e)[i]? with
    | none =>
      unfold conflict at hc
      rw [hi] at hc
      simp at hc
    | some a =>
      rw [conflict_eq_conflictE hi hl] at hc
      unfold conflictE at hc
      split at hc
      · rename_i x y _ hy
        exact he y hy
      · simp at hc
  have ec : conflict (t.push e) i j = conflict t i j :=
    conflict_congr (getElem?_of_prefix pre (by omega)) (getElem?_of_prefix pre hjt)
  exact races_intro hij hjt (ec.symm.trans hc) fun htg => hnot (transGen_of_extension pre htg)

/-- A trace with more events that are no accesses has a race only where the
trace has one. -/
theorem race_of_append : ∀ {es : List Event} {t t' : Array Event}, Race t' → t'.toList = t.toList ++ es →
    (∀ e ∈ es, ∀ x, e.kind ≠ .access x) → Race t
  | [], t, t', h, eq, _ => by
    have same : t' = t := by simpa using congrArg List.toArray eq
    exact same ▸ h
  | e :: es, t, t', h, eq, quiet =>
    race_of_push (race_of_append (t := t.push e) h (by rw [eq, Array.toList_push, List.append_assoc]; rfl)
      fun x hx => quiet x (List.mem_cons_of_mem _ hx)) (quiet e List.mem_cons_self)

/-- The start of an execution has no race: it makes no access. -/
theorem start_raceFree {C P : Type} [Code C P] (c : C) : ¬ Race (Machine.start c : Machine P).trace := by
  intro race
  obtain ⟨i, _, found⟩ := List.any_eq_true.mp race
  obtain ⟨j, _, found⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true] at found
  have accesses := found.1.2
  unfold conflict at accesses
  split at accesses
  · rename_i first second
    have mem := List.mem_of_getElem? ((Array.getElem?_toList).trans first)
    obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event mem <;> simp at k
  · cases accesses

end Kernel
