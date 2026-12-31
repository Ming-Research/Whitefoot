module

public import Whitefoot.OwnProofs.CaptureEdges
public import Whitefoot.StateProof.Header.CaptureAnswers

/-! # Read the published positions of the actual incoming path -/

@[expose] public section


namespace Kernel.ArrivalValues

open StateProof.SavedPaths

variable {T : Type} {σ : StateSetting} {old val : Valuation} {j : Nat} {g : String}

/-- The whole list includes both endpoints of each range, even where
the state publishes only the indices before that range. -/
theorem converted_positions {r : SRoot} {pre : List StepTag} {ss : List (StepR T)}
    (agree : Joins.HeaderAgree val old j g r pre ss) :
    ((headerSteps j g r pre ss).flatMap StepR.syms).map val =
      (ss.flatMap StepR.syms).map old := by
  induction ss generalizing pre with
  | nil => rfl
  | cons step tail ih =>
    simp only [Joins.HeaderAgree] at agree
    obtain ⟨atStep, rest⟩ := agree
    have suffix := ih (pre := pre ++ [step.tag]) rest
    rw [headerSteps, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, suffix]
    have one : (step.atHeader j g r pre).syms.map val = step.syms.map old := by
      cases step <;> simp only [StepR.atHeader, StepR.syms, List.map_cons, List.map_nil, List.cons.injEq]
      all_goals
        first
        | exact True.intro
        | exact ⟨atStep 0 _ rfl, True.intro⟩
        | exact ⟨atStep 0 _ rfl, atStep 1 _ rfl, True.intro⟩
    rw [one]

private theorem same_count {p q : SPath} {here incoming : String → Option Int}
    (path : SamePath here incoming p q) : p.subscripts.length = q.subscripts.length := by
  induction path with
  | nil => rfl
  | field _ _ ih => exact ih
  | payload _ _ _ ih => exact ih
  | index _ _ ih => exact congrArg Nat.succ ih

/-- The operand at each published position is read on the incoming
path. The remaining positions may be missing from the state. -/
def IncomingPositions (I : State σ) (entry : SValuation) (t : RefTarget)
    (ss : List (StepR T)) (v : Valuation) (count : Nat) : Prop :=
  ∀ k < count, ∀ y i, t.path.subscripts[k]? = some y →
    (ss.flatMap StepR.syms)[k]? = some i →
    contentIndex (evalAll σ entry I) y = some (Int.ofNat (v i))

/-- Combine the actual conversion equations with the names and recorded
values supplied by the header correspondence. No query answer is used. -/
theorem published_positions {r : SRoot} {ss ps : List (StepR T)} {I S : State σ}
    {entry u : SValuation} {t p : RefTarget} {heads : Nat → Option String}
    {front tail : SPath}
    (agree : Joins.HeaderAgree val old j g r [] ss)
    (retained : ps <+: headerSteps j g r [] ss)
    (size : (ps.flatMap StepR.syms).length = p.path.subscripts.length)
    (names : ∀ e ∈ (ps.flatMap StepR.syms).zip p.path.subscripts, identityIn heads S e.1 = some e.2)
    (split : t.path = front ++ tail)
    (path : SamePath (contentIndex (evalAll σ u S)) (contentIndex (evalAll σ entry I)) p.path front)
    (records : HeaderPaths.Recorded I S entry u t p)
    (incoming : IncomingPositions I entry t ss old p.path.subscripts.length) :
    ∀ sym ∈ ps.flatMap StepR.syms, ∃ x, identityIn heads S sym = some x ∧
      contentIndex (evalAll σ u S) x = some (Int.ofNat (val sym)) := by
  intro sym member
  obtain ⟨k, atSym⟩ := List.mem_iff_getElem?.mp member
  have lt := (List.getElem?_eq_some_iff.mp atSym).1
  have short : k < p.path.subscripts.length := by rw [← size]; exact lt
  have inside : k < front.subscripts.length := by rw [← same_count path]; exact short
  obtain ⟨x, atX⟩ : ∃ x, p.path.subscripts[k]? = some x := ⟨_, List.getElem?_eq_getElem short⟩
  obtain ⟨y, atY⟩ : ∃ y, t.path.subscripts[k]? = some y := by
    have joined : t.path.subscripts = front.subscripts ++ tail.subscripts := by
      rw [split]
      exact List.filterMap_append
    rw [joined, List.getElem?_append_left inside]
    exact ⟨_, List.getElem?_eq_getElem inside⟩
  have key := names (sym, x) (List.mem_of_getElem? (i := k) (List.getElem?_zip_eq_some.mpr ⟨atSym, atX⟩))
  have paired : (x, y) ∈ p.path.subscripts.zip t.path.subscripts :=
    List.mem_of_getElem? (i := k) (List.getElem?_zip_eq_some.mpr ⟨atX, atY⟩)
  obtain ⟨extra, eq⟩ := retained
  have values := converted_positions agree
  rw [← eq, List.flatMap_append, List.map_append] at values
  have hit : ((ss.flatMap StepR.syms).map old)[k]? = some (val sym) := by
    have inMap : k < ((ps.flatMap StepR.syms).map val).length := by rw [List.length_map]; exact lt
    rw [← values, List.getElem?_append_left inMap]
    simp only [List.getElem?_map, atSym, Option.map_some]
  rw [List.getElem?_map] at hit
  obtain ⟨i, atI, value⟩ := Option.map_eq_some_iff.mp hit
  have operand := incoming k short y i atY atI
  rw [value] at operand
  obtain ⟨z, left, _, right⟩ := records x y paired
  have same : z = Int.ofNat (val sym) := Option.some.inj (by
    simpa [contentIndex, contentValue, left] using operand)
  exact ⟨x, key, by simp [contentIndex, contentValue, right, same]⟩

open CaptureArrival in
/-- Use the history selected on the edge, before the header shortened
the path. The incoming operand evidence is about the tracked source
and the state on entry, independently of the new valuation. -/
theorem arrived_reading [DecidableEq T] {C P : Type} [Code C P] {d : RowDone C P T}
    {G : TargetMap} {origin : Holder T → Loc T → Prop} {x : Holder T} {loc : Loc T}
    {ps : List (StepR T)} {I S : State σ} {entry u : SValuation} {t p : RefTarget}
    {heads : Nat → Option String} {front tail : SPath} {b : Body T} {point : Nat}
    (arrived : Arrived d j G origin val x loc) (rebound : x.name ∈ reboundAt d.b j)
    (prefixSteps : ps <+: loc.known.steps)
    (size : (ps.flatMap StepR.syms).length = p.path.subscripts.length)
    (names : ∀ e ∈ (ps.flatMap StepR.syms).zip p.path.subscripts, identityIn heads S e.1 = some e.2)
    (split : t.path = front ++ tail)
    (path : SamePath (contentIndex (evalAll σ u S)) (contentIndex (evalAll σ entry I)) p.path front)
    (records : HeaderPaths.Recorded I S entry u t p)
    (incoming : ∀ h ∈ d.output.holders, h.name = x.name → ∀ w,
      Tracked d G d.store d.events (CaptureArrival.history d origin d.node.evs.reverse) h w →
      loc.known.root = w.loc.known.root →
      IncomingPositions I entry t w.loc.known.steps (d.R.val d.m d.f) p.path.subscripts.length)
    {sym : Sym} {y : String} (member : sym ∈ ps.flatMap StepR.syms)
    (read : symValue heads b point S sym = some y) :
    ∃ z, contentIndex (evalAll σ u S) y = some z ∧ 0 ≤ z ∧ val sym = z.toNat := by
  obtain ⟨h, mem, eq, w, tracked, root, changed, _⟩ := arrived
  obtain ⟨agree, retained⟩ := changed rebound
  obtain ⟨name, key, value⟩ := published_positions agree (prefixSteps.trans retained)
    size names split path records (incoming h mem eq w tracked root) sym member
  have same : name = y := by
    cases sym with
    | «at» _ => simp [identityIn] at key
    | header _ _ _ _ _ => exact Option.some.inj (key.symm.trans read)
  subst name
  exact ⟨_, value, Int.natCast_nonneg _, rfl⟩

/-- A successful read of a guarded count forces the guard to have
selected its source. Both ways of finding the count therefore use
the elements of the saved reference at this same valuation. -/
theorem extent_reading {S : State σ} {u : SValuation} {ref x : String}
    {base : RunBase} {es keys : List Place} (wf : S.WellFormed = true)
    (lookup : S.extentOf ref = some x)
    (held : contentIn (evalAll σ u S) ref = some (.range base es keys))
    (present : (contentIn (evalAll σ u S) x).isSome = true) :
    contentIndex (evalAll σ u S) x = some (Int.ofNat es.length) := by
  unfold State.extentOf at lookup
  dsimp only at lookup
  split at lookup
  · next n found =>
    cases lookup
    have member := List.mem_of_find?_eq_some found
    have counts := List.find?_some found
    split at counts
    · next ts y guarded =>
      obtain ⟨m, atY, direct⟩ := (Option.any_eq_true _ _).mp counts
      obtain ⟨node, name⟩ := StateProof.node?_mem atY
      have kind : m.kind = .val (.extent ref) := by
        split at direct
        · next r eq =>
          have same : r = ref := beq_iff_eq.mp direct
          rwa [same] at eq
        · contradiction
      obtain ⟨v, read⟩ := Option.isSome_iff_exists.mp present
      have eval := StateProof.Growing.val_content wf member guarded read
      have active : activeChoice u (evalAll σ u S) ts = true := by
        cases choice : activeChoice u (evalAll σ u S) ts with
        | false => simp [nodeContent, guarded, choice] at eval
        | true => rfl
      have source : contentIn (evalAll σ u S) y = some v := by
        simpa [nodeContent, guarded, active] using eval
      apply guarded_extent_reading wf member guarded active present
      rw [← name]
      exact saved_extent_reading wf node kind held (by rw [name, source]; rfl)
    · contradiction
  · obtain ⟨n, found, rfl⟩ := Option.map_eq_some_iff.mp lookup
    have direct := List.find?_some found
    refine saved_extent_reading wf (List.mem_of_find?_eq_some found) ?_ held present
    split at direct
    · next r eq =>
      have same : r = ref := beq_iff_eq.mp direct
      rwa [same] at eq
    · contradiction

end Kernel.ArrivalValues
