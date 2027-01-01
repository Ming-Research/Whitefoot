import Whitefoot.ConcurrencyProof.JoinReduce
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.WalkClosure
import Fixtures.JoinHandleProof

/-! # The positions and the join of the frozen-handle example (#1131)

`JoinHandleProof.lean` proves `MemberFacts` at the ready join. Here Lean
proves, at the actual machines, the starter's paused position, the child's
completed position, the waiting, readiness, launch and availability of the
join, the committed reduction, and the replay of the one child on the
starter's stack.

The comparison by storage need that `MemberPosition` made before #1131
(`Old`) then contradicts itself at this join: the starter's frame still
selects the frozen object through `r`, every step outside the starter keeps
that object, and yet the actual child ended its last handle, so no
position on the starter's run alone matches the committed join
(`old_fails`). The comparison by lifetime (`MemberRetained`) resumes at
the machine where the starter's frame is resumed (`resumes`).
-/

namespace Probe.JoinHandleProof

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples
  Probe.MemberOrigins

/-! ## Comparing stores, counts and strands -/

theorem root?_none {s : Store} {r : Root} (h : r ∉ s.roots.map (·.1)) : s.root? r = none := by
  unfold Store.root?
  cases e : s.roots.find? (·.1 == r) with
  | none => rfl
  | some a =>
    have he : a.1 = r := by simpa using List.find?_some e
    exact absurd (List.mem_map.mpr ⟨a, List.mem_of_find?_eq_some e, he⟩) h

/-- The roots at which two stores hold different values. -/
def differing (s t : Store) : List Root :=
  ((s.roots ++ t.roots).map (·.1)).filter fun r => s.root? r != t.root? r

theorem root?_eq {s t : Store} {r : Root} (h : r ∉ differing s t) : s.root? r = t.root? r := by
  by_cases hs : r ∈ (s.roots ++ t.roots).map (·.1)
  · cases e : (s.root? r != t.root? r) with
    | true => exact absurd (List.mem_filter.mpr ⟨hs, e⟩) h
    | false => simpa using e
  · simp only [List.map_append, List.mem_append, not_or] at hs
    rw [root?_none hs.1, root?_none hs.2]

theorem contains_congr {l l' : List ActId} {a : ActId} (h : a ∈ l ↔ a ∈ l') :
    l.contains a = l'.contains a :=
  Bool.eq_iff_iff.mpr (by rw [List.contains_iff_mem, List.contains_iff_mem]; exact h)

/-- Whether two stores have the same activations. -/
def actsAgree (s t : Store) : Bool :=
  (s.acts ++ t.acts).all fun a => decide (a ∈ s.acts ↔ a ∈ t.acts)

theorem acts_iff {s t : Store} (h : actsAgree s t = true) (a : ActId) : a ∈ s.acts ↔ a ∈ t.acts := by
  by_cases ha : a ∈ s.acts ++ t.acts
  · exact of_decide_eq_true (List.all_eq_true.mp h a ha)
  · simp only [List.mem_append, not_or] at ha
    simp [ha.1, ha.2]

theorem rootExists_eq {s t : Store} (h : actsAgree s t = true) (r : Root) :
    s.rootExists r = t.rootExists r := by
  cases r with
  | binding act name => exact contains_congr (acts_iff h act)
  | _ => rfl

theorem agrees_of {s t : Store} {p : Place} (h : actsAgree s t = true)
    (hr : p.root ∉ differing s t) : PlaceAgrees s t p :=
  PlaceFrame.by_root (rootExists_eq h _) (root?_eq hr)

theorem agrees_symm {s t : Store} {p : Place} (h : PlaceAgrees s t p) : PlaceAgrees t s p :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

theorem at_root {s t : Store} {p : Place} {r : Root} (hp : p.root = r)
    (ex : s.rootExists r = t.rootExists r) (eq : s.root? r = t.root? r) : PlaceAgrees s t p := by
  subst hp
  exact PlaceFrame.by_root ex eq

/-- Two stores with the same activations that differ at most at the frozen
value and at `b`. -/
def onlyTwo (s t : Store) : Bool :=
  actsAgree s t && (differing s t).all fun r => r == objectValue.root || r == JoinHandle.other.root

theorem two_cases {s t : Store} (h : onlyTwo s t = true) (p : Place) :
    PlaceAgrees s t p ∨ p.root = objectValue.root ∨ p.root = JoinHandle.other.root := by
  simp only [onlyTwo, Bool.and_eq_true, List.all_eq_true] at h
  by_cases hd : p.root ∈ differing s t
  · have e := h.2 _ hd
    simp only [Bool.or_eq_true, beq_iff_eq] at e
    exact .inr e
  · exact .inl (agrees_of h.1 hd)

/-- Two stores that differ only in the bindings of one activation, which
only one of them has. -/
def agreeExcept (s t : Store) (x : ActId) : Bool :=
  (s.acts ++ t.acts).all (fun a => a == x || decide (a ∈ s.acts ↔ a ∈ t.acts)) &&
    (differing s t).all fun r =>
      match r with
      | .binding a _ => a == x
      | _ => false

theorem agree_except {s t : Store} {x : ActId} (h : agreeExcept s t x = true) {p : Place}
    (hp : ∀ name, p.root ≠ .binding x name) : PlaceAgrees s t p := by
  simp only [agreeExcept, Bool.and_eq_true, List.all_eq_true] at h
  apply PlaceFrame.by_root
  · cases hr : p.root with
    | binding a name =>
      by_cases ha : a = x
      · exact absurd (ha ▸ hr) (hp name)
      · apply contains_congr
        by_cases hm : a ∈ s.acts ++ t.acts
        · have e := h.1 a hm
          simp only [Bool.or_eq_true, beq_iff_eq, ha, false_or, decide_eq_true_eq] at e
          exact e
        · simp only [List.mem_append, not_or] at hm
          simp [hm.1, hm.2]
    | _ => rfl
  · apply root?_eq
    intro hd
    have e := h.2 _ hd
    cases hr : p.root with
    | binding a name =>
      rw [hr] at e
      simp only [beq_iff_eq] at e
      exact hp name (by rw [hr, e])
    | _ => rw [hr] at e; simp at e

/-- Whether two stores agree on every binding of an activation. -/
def bindingsAgree (s t : Store) (act : ActId) : Bool :=
  ((s.roots ++ t.roots).map (·.1)).all fun r =>
    match r with
    | .binding a _ => a != act || s.root? r == t.root? r
    | _ => true

theorem bindings_of {s t : Store} {act : ActId} (h : bindingsAgree s t act = true) (name : String) :
    s.get? (Place.binding act name) = t.get? (Place.binding act name) := by
  show s.root? (.binding act name) = t.root? (.binding act name)
  by_cases hm : Root.binding act name ∈ (s.roots ++ t.roots).map (·.1)
  · have e := List.all_eq_true.mp h _ hm
    simpa using e
  · simp only [List.map_append, List.mem_append, not_or] at hm
    rw [root?_none hm.1, root?_none hm.2]

/-- A store with no binding of an activation. -/
def noBindings (s : Store) (x : ActId) : Bool :=
  s.roots.all fun e =>
    match e.1 with
    | .binding a _ => a != x
    | _ => true

theorem no_bindings {s : Store} {x : ActId} (h : noBindings s x = true) (name : String) :
    s.root? (.binding x name) = none := by
  apply root?_none
  intro hm
  obtain ⟨e, he, root⟩ := List.mem_map.mp hm
  have k := List.all_eq_true.mp h e he
  simp only [root, bne_self_eq_false] at k
  cases k

/-- The activations of one store are those of another but one. -/
def actsWithout (s t : Store) (x : ActId) : Bool :=
  (s.acts ++ t.acts).all fun a => decide (a ∈ s.acts ↔ a ∈ t.acts ∧ a ≠ x)

theorem acts_without {s t : Store} {x : ActId} (h : actsWithout s t x = true) (a : ActId) :
    a ∈ s.acts ↔ a ∈ t.acts ∧ a ≠ x := by
  by_cases ha : a ∈ s.acts ++ t.acts
  · exact of_decide_eq_true (List.all_eq_true.mp h a ha)
  · simp only [List.mem_append, not_or] at ha
    simp [ha.1, ha.2]

/-- A store keeps no activation of the subtree `z` but `(z, 0)`. -/
def onlyFirstUnder (s : Store) (z : StrandId) : Bool :=
  s.acts.all fun a => !z.isPrefixOf a.1 || a == (z, 0)

theorem only_first_under {s : Store} {z : StrandId} (h : onlyFirstUnder s z = true) :
    ∀ a : ActId, z <+: a.1 → a ∈ s.acts → a = (z, 0) := by
  intro a ha mem
  have e := List.all_eq_true.mp h a mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at e
  rcases e with np | e
  · rw [List.isPrefixOf_iff_prefix.mpr ha] at np
    cases np
  · exact e

theorem counts_default {m : Machine Pt} {o : StrandId} (h : o ∉ m.origins.map (·.1)) :
    m.counts o = {} := by
  unfold Machine.counts
  cases e : m.origins.find? (·.1 == o) with
  | none => rfl
  | some a =>
    have he : a.1 = o := by simpa using List.find?_some e
    exact absurd (List.mem_map.mpr ⟨a, List.mem_of_find?_eq_some e, he⟩) h

theorem obj?_default {m : Machine Pt} {o : ObjId} (h : o ∉ m.objects.map (·.1)) :
    m.obj? o = none := by
  unfold Machine.obj?
  cases e : m.objects.find? (·.1 == o) with
  | none => rfl
  | some a =>
    have he : a.1 = o := by simpa using List.find?_some e
    exact absurd (List.mem_map.mpr ⟨a, List.mem_of_find?_eq_some e, he⟩) h

/-- Two machines have the same record of every object born under `z`. -/
def objectsAgreeUnder (m n : Machine Pt) (z : StrandId) : Bool :=
  ((m.objects ++ n.objects).map (·.1)).all fun o => !z.isPrefixOf o.1 || m.obj? o == n.obj? o

theorem objects_under {m n : Machine Pt} {z : StrandId} (h : objectsAgreeUnder m n z = true) :
    ∀ o : ObjId, z <+: o.1 → m.obj? o = n.obj? o := by
  intro o ho
  by_cases hm : o ∈ (m.objects ++ n.objects).map (·.1)
  · have e := List.all_eq_true.mp h o hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at e
    rcases e with np | e
    · rw [List.isPrefixOf_iff_prefix.mpr ho] at np
      cases np
    · exact e
  · simp only [List.map_append, List.mem_append, not_or] at hm
    rw [obj?_default hm.1, obj?_default hm.2]

/-- Two machines agree on the counts of every origin under `y`. -/
def countsAgree (m n : Machine Pt) (y : StrandId) : Bool :=
  ((m.origins ++ n.origins).map (·.1)).all fun o => !y.isPrefixOf o || m.counts o == n.counts o

theorem counts_of {m n : Machine Pt} {y : StrandId} (h : countsAgree m n y = true) :
    ∀ o, y <+: o → m.counts o = n.counts o := by
  intro o ho
  by_cases hm : o ∈ (m.origins ++ n.origins).map (·.1)
  · have e := List.all_eq_true.mp h o hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at e
    rcases e with np | e
    · rw [List.isPrefixOf_iff_prefix.mpr ho] at np
      cases np
    · exact e
  · simp only [List.map_append, List.mem_append, not_or] at hm
    rw [counts_default hm.1, counts_default hm.2]

/-- The counts after a replay: the child's own from its run alone, the
others' from the machine the replay starts at. -/
def countsSplit (out v q : Machine Pt) (z : StrandId) : Bool :=
  ((out.origins ++ v.origins ++ q.origins).map (·.1)).all fun o =>
    out.counts o == if z.isPrefixOf o then v.counts o else q.counts o

theorem counts_split {out v q : Machine Pt} {z : StrandId} (h : countsSplit out v q z = true)
    (o : StrandId) : out.counts o = if z.isPrefixOf o then v.counts o else q.counts o := by
  by_cases hm : o ∈ (out.origins ++ v.origins ++ q.origins).map (·.1)
  · exact beq_iff_eq.mp (List.all_eq_true.mp h o hm)
  · simp only [List.map_append, List.mem_append, not_or] at hm
    rw [counts_default hm.1.1, counts_default hm.1.2, counts_default hm.2]
    split <;> rfl

theorem mem_drop {l : Array Event} {n i : Nat} {e : Event} (hi : n ≤ i) (h : l[i]? = some e) :
    e ∈ l.toList.drop n := by
  rw [← Array.getElem?_toList] at h
  exact List.mem_of_getElem? (show (l.toList.drop n)[i - n]? = some e by
    rw [List.getElem?_drop, Nat.add_sub_cancel' hi]
    exact h)

/-- Every access a machine's trace records from position `k₀` on is at a
root two stores agree on. -/
def accessesAgree (v : Machine Pt) (k₀ : Nat) (s t : Store) : Bool :=
  (v.trace.toList.drop k₀).all fun e =>
    match e.kind with
    | .access a => s.rootExists a.place.root == t.rootExists a.place.root &&
        s.root? a.place.root == t.root? a.place.root
    | _ => true

theorem accesses_of {v : Machine Pt} {k₀ : Nat} {s t : Store} (h : accessesAgree v k₀ s t = true)
    {i : Nat} {e : Event} {a : Access} (hi : k₀ ≤ i) (he : v.trace[i]? = some e)
    (hk : e.kind = .access a) : PlaceAgrees s t a.place := by
  have k := List.all_eq_true.mp h e (mem_drop hi he)
  simp only [hk, Bool.and_eq_true, beq_iff_eq] at k
  exact PlaceFrame.by_root k.1 k.2

/-- Every write a machine's trace records from position `k₀` on is under a
binding of one activation. -/
def writesInAct (v : Machine Pt) (k₀ : Nat) (x : ActId) : Bool :=
  (v.trace.toList.drop k₀).all fun e =>
    match e.kind with
    | .access a => !a.writes ||
        match a.place.root with
        | .binding b _ => b == x
        | _ => false
    | _ => true

theorem writes_in {v : Machine Pt} {k₀ : Nat} {x : ActId} (h : writesInAct v k₀ x = true)
    {i : Nat} {e : Event} {a : Access} {p : Place} (hi : k₀ ≤ i) (he : v.trace[i]? = some e)
    (hk : e.kind = .access a) (hw : a.writes = true) (hc : a.place.covers p = true) :
    ∃ name, p.root = .binding x name := by
  have k := List.all_eq_true.mp h e (mem_drop hi he)
  simp only [hk, hw, Bool.not_true, Bool.false_or] at k
  have hroot : p.root = a.place.root := by
    simp only [Place.covers, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1
  revert k
  cases hr : a.place.root with
  | binding b name =>
    intro hb
    simp only [beq_iff_eq] at hb
    exact ⟨name, by rw [hroot, hr, hb]⟩
  | _ => intro hb; simp at hb

theorem not_prefix {a b : StrandId} (h : a.isPrefixOf b = false) : ¬ a <+: b := by
  intro hp
  rw [List.isPrefixOf_iff_prefix.mpr hp] at h
  cases h

theorem some_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o with
  | none => cases h
  | some x => rfl

theorem mode_run {md : Mode Pt} (h : (md matches .run) = true) : md = .run := by
  cases md <;> simp_all

/-- Whether a mode waits for exactly these strands, with no cells. -/
def joiningAt (md : Mode Pt) (ids : List StrandId) (nx : Pt) : Bool :=
  match md with
  | .joining is cs n => is == ids && cs.isEmpty && n == nx
  | _ => false

theorem mode_joining {md : Mode Pt} {ids : List StrandId} {nx : Pt} (h : joiningAt md ids nx = true) :
    md = .joining ids [] nx := by
  cases md <;> simp_all [joiningAt]

/-- Two modes both running, or both waiting for the child at the inner join. -/
def sameMode (a b : Mode Pt) : Bool :=
  ((a matches .run) && (b matches .run)) ||
    (joiningAt a [childId] (1, 1) && joiningAt b [childId] (1, 1))

theorem mode_eq {a b : Mode Pt} (h : sameMode a b = true) : a = b := by
  simp only [sameMode, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [mode_run ha, mode_run hb]
  · rw [mode_joining ha, mode_joining hb]

/-- Two reaches agree, neither with a cell of an enclosing site. -/
def sameReach (a b : StrandReach) : Bool :=
  a.holding == b.holding && a.readOnly == b.readOnly && a.redirect.isEmpty && b.redirect.isEmpty

theorem eq_of_sameReach {a b : StrandReach} (h : sameReach a b = true) : a = b := by
  obtain ⟨holding, readOnly, redirect⟩ := a
  obtain ⟨holding', readOnly', redirect'⟩ := b
  simp only [sameReach, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hh, hr⟩, hd⟩, hd'⟩ := h
  subst hh hr hd hd'
  rfl

/-- Two strands agree in every field, with nothing owed and no cell of an
enclosing site. -/
def sameStrand (s t : Strand Pt) : Bool :=
  s.id == t.id && s.frames == t.frames && sameMode s.mode t.mode &&
    s.pending.isEmpty && t.pending.isEmpty && s.holding == t.holding && s.readOnly == t.readOnly &&
    s.completed == t.completed && s.member == t.member && s.starter == t.starter &&
    s.redirect.isEmpty && t.redirect.isEmpty && s.within == t.within && s.withinReadOnly == t.withinReadOnly &&
    s.resultTo == t.resultTo && s.result == t.result && s.resultRelease.isNone &&
    t.resultRelease.isNone && s.steps == t.steps && s.windows == t.windows

theorem eq_of_sameStrand {s t : Strand Pt} (h : sameStrand s t = true) : s = t := by
  obtain ⟨id, frames, mode, pending, holding, readOnly, completed, member, starter, redirect,
    within, withinReadOnly, resultTo, result, resultRelease, steps, windows⟩ := s
  obtain ⟨id', frames', mode', pending', holding', readOnly', completed', member', starter',
    redirect', within', withinReadOnly', resultTo', result', resultRelease', steps', windows'⟩ := t
  simp only [sameStrand, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hid, hfr⟩, hm⟩, hp⟩, hp'⟩, hh⟩, hr⟩, hc⟩, hmem⟩, hs⟩, hred⟩,
    hred'⟩, hw⟩, hwr⟩, hrt⟩, hres⟩, hrr⟩, hrr'⟩, hst⟩, hwin⟩ := h
  have e := mode_eq hm
  subst hid hfr e hp hp' hh hr hc hmem hs hred hred' hw hwr hrt hres hrr hrr' hst hwin
  rfl

/-- The fields `MemberControl` compares, both strands running with nothing owed. -/
def controlB (st t : Strand Pt) : Bool :=
  st.frames == t.frames && st.completed == t.completed && sameReach st.reach t.reach &&
    st.pending.isEmpty && t.pending.isEmpty && (st.mode matches .run) && (t.mode matches .run) &&
    st.id == t.id && st.member && t.member && st.resultTo.isNone && t.resultTo.isNone

theorem control_of {m n : Machine Pt} {st t : Strand Pt} (h : controlB st t = true) :
    MemberControl m n st t := by
  simp only [controlB, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, hc⟩, hr⟩, hs⟩, ht⟩, rs⟩, rt⟩, hid⟩, ms⟩, mt⟩, os⟩, ot⟩ := h
  exact ⟨hf, hc, eq_of_sameReach hr, by rw [hs, ht]; simp, by simp [ht], mode_run rs, mode_run rt, hid, ms, mt, os, ot⟩

/-! ## The machines and strands of the example -/

def noStrand : Strand Pt := { id := [], frames := [] }
def noFrame : Frame Pt := { point := (0, 0), act := ([], 0), origin := [] }

/-- A strand of a machine of the example. -/
def strandOf (m : Machine Pt) (y : StrandId) : Strand Pt := (m.strand? y).getD noStrand

theorem strandOf_eq {m : Machine Pt} {y : StrandId} (h : (m.strand? y).isSome = true) :
    m.strand? y = some (strandOf m y) :=
  some_getD h

theorem born_step : stepBy prog takeEnv (mach bornS) [] = some (mach outerS) :=
  step_mach (sched := bornS) (s := []) some_born some_outer
theorem inner_step : stepBy prog takeEnv (mach outerS) starterId = some (mach innerS) :=
  step_mach (sched := outerS) (s := starterId) some_outer some_inner
theorem release_step :
    stepAt prog takeEnv (mach relBeforeS) (.strand siblingId) = some (mach releaseS) :=
  step_mach (sched := relBeforeS) (s := siblingId) some_relBefore some_release

theorem outer_inner : Reaches prog takeEnv (mach outerS) (mach innerS) :=
  reaches_between (s₁ := outerS) (s₂ := [starterId]) some_outer some_inner
theorem inner_relBefore : Reaches prog takeEnv (mach innerS) (mach relBeforeS) :=
  reaches_between (s₁ := innerS) (s₂ := [siblingId]) some_inner some_relBefore
theorem release_ready : Reaches prog takeEnv (mach releaseS) (mach readyS) :=
  reaches_between (s₁ := releaseS) (s₂ := List.replicate 5 childId) some_release some_ready
theorem inner_ready : Reaches prog takeEnv (mach innerS) (mach readyS) :=
  reaches_append inner_relBefore (.step _ _ _ _ release_step release_ready)
theorem release_joined : Reaches prog takeEnv (mach releaseS) (mach joinedS) :=
  reaches_append release_ready (.step _ _ _ (.strand starterId) ready_step (.refl _))
theorem outer_joined : Reaches prog takeEnv (mach outerS) (mach joinedS) :=
  reaches_append (reaches_append outer_inner inner_ready)
    (.step _ _ _ (.strand starterId) ready_step (.refl _))
theorem outer_relBefore : Reaches prog takeEnv (mach outerS) (mach relBeforeS) :=
  reaches_append outer_inner inner_relBefore

/-- The member keys of the starter and of its child. -/
def starterKey : MemberKey := { origin := [], site := 0, index := 0, taken := true }
def childKey : MemberKey := { origin := starterId, site := 0, index := 0, taken := true }

/-- The starter at its birth, at the ready join and after it; the child at
the inner launch and at the ready join. -/
def starterAt : Strand Pt := strandOf (mach outerS) starterId
def readyAt : Strand Pt := strandOf (mach readyS) starterId
def resumedAt : Strand Pt := strandOf (mach joinedS) starterId
def childBorn : Strand Pt := strandOf (mach innerS) childId
def childAt : Strand Pt := strandOf (mach readyS) childId

theorem starterAt_eq : (mach outerS).strand? starterId = some starterAt := strandOf_eq (by decide +kernel)
theorem readyAt_eq : (mach readyS).strand? starterId = some readyAt := strandOf_eq (by decide +kernel)
theorem resumedAt_eq : (mach joinedS).strand? starterId = some resumedAt := strandOf_eq (by decide +kernel)
theorem childBorn_eq : (mach innerS).strand? childId = some childBorn := strandOf_eq (by decide +kernel)
theorem childAt_eq : (mach readyS).strand? childId = some childAt := strandOf_eq (by decide +kernel)

theorem starter_id : starterAt.id = starterId := by decide +kernel
theorem starter_run : starterAt.mode = .run := mode_run (by decide +kernel)
theorem starter_pending : starterAt.pending = [] := List.isEmpty_iff.mp (by decide +kernel)

/-- The starter's frame, at the row that launches its child. -/
def innerFrame : Frame Pt := starterAt.frames.headD noFrame
/-- That frame at the point after the inner site. -/
def resumeFrame : Frame Pt := { innerFrame with point := (1, 1) }

theorem starter_frames : starterAt.frames = [innerFrame] := by decide +kernel

/-! ## The inner site -/

/-- The row that launches the child, as the starter executes it. -/
def launchRow : RowResult Pt :=
  execRow starterAt.reach (Code.rowAt prog innerFrame.point innerFrame.act) (mach outerS).store []

def rowStore : RowResult Pt → Store
  | .ok s _ _ => s
  | .stuck _ => {}

def rowEvents : RowResult Pt → List RowEvent
  | .ok _ e _ => e
  | .stuck _ => []

def rowEntries : RowResult Pt → List (Pt × List (String × Held))
  | .ok _ _ (.overlap e _ _) => e
  | _ => []

/-- A row that launches an overlap with no cells, continuing at `(1, 1)`. -/
def rowShape : RowResult Pt → Bool
  | .ok _ _ (.overlap _ cells nx) => cells.isEmpty && nx == (1, 1)
  | _ => false

theorem row_eq {r : RowResult Pt} (h : rowShape r = true) :
    r = .ok (rowStore r) (rowEvents r) (.overlap (rowEntries r) [] (1, 1)) := by
  match r, h with
  | .ok s e (.overlap ents cells nx), h =>
    simp only [rowShape, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

def site : MemberSite Pt where
  before := mach outerS
  starter := starterAt
  frame := innerFrame
  entries := rowEntries launchRow
  cells := []
  next := (1, 1)
  store := rowStore launchRow
  start := mach innerS

theorem site_id : site.starter.id = starterId := starter_id

theorem site_occurs {m : Machine Pt} (reach : Reaches prog takeEnv (mach innerS) m) :
    site.Occurs prog takeEnv m := by
  refine ⟨reaches_mach some_outer, ?_, starter_run, starter_pending, ⟨[], starter_frames⟩,
    ⟨rowEvents launchRow, row_eq (by decide +kernel)⟩, rfl, ?_, reach⟩
  · rw [site_id]; exact starterAt_eq
  · rw [site_id]; exact inner_step

/-- The child's one entry and its frame. -/
def theEntry : Pt × List (String × Held) := (rowEntries launchRow).headD ((0, 0), [])
def childFrame : Frame Pt := { point := theEntry.1, act := (childId, 0), origin := childId }

theorem entries_eq : site.entries = [theEntry] := by decide +kernel

/-! ## The runs alone -/

/-- The starter alone from its birth: the child launched in order, then
the child's frames until the starter's own frame resumes. -/
def soloLaunch : Machine Pt := (stepBy prog takeEnv.solo (mach outerS) starterId).getD {}
def inChild (m : Machine Pt) : Bool := childId.isPrefixOf (m.originOf starterId)
def soloResumed : Machine Pt := runWhile prog takeEnv.solo starterId inChild 8 soloLaunch
/-- The child alone from the inner launch, to its return. -/
def childEnd : Machine Pt := runWhile prog takeEnv.solo childId (fun _ => true) 8 (mach innerS)

theorem solo_launch : stepBy prog takeEnv.solo (mach outerS) starterId = some soloLaunch :=
  some_getD (by decide +kernel)

theorem solo_resumed :
    StepsAlone prog takeEnv.solo starterId (fun a => childId <+: a.originOf starterId) soloLaunch
      soloResumed :=
  alone_weaken (fun _ h => List.isPrefixOf_iff_prefix.mp h) (runWhile_alone 8 soloLaunch)

theorem child_alone : StepsAlone prog takeEnv.solo childId (fun _ => True) (mach innerS) childEnd :=
  alone_weaken (fun _ _ => trivial) (runWhile_alone 8 (mach innerS))

def launchAt : Strand Pt := strandOf soloLaunch starterId
def soloAt : Strand Pt := strandOf soloResumed starterId
def childEndAt : Strand Pt := strandOf childEnd childId

theorem launchAt_eq : soloLaunch.strand? starterId = some launchAt := strandOf_eq (by decide +kernel)
theorem soloAt_eq : soloResumed.strand? starterId = some soloAt := strandOf_eq (by decide +kernel)
theorem childEndAt_eq : childEnd.strand? childId = some childEndAt := strandOf_eq (by decide +kernel)

/-! ## The two ways a protected place can differ -/

/-- The actual child ended the object's last handle before the join. -/
theorem dead_ready : ((mach readyS).obj? firstObject).all Obj.live = false := by decide +kernel
theorem dead_joined : ((mach joinedS).obj? firstObject).all Obj.live = false := by decide +kernel

theorem not_retained {m n : Machine Pt} {t : Strand Pt} {p : Place} (hp : p.root = objectValue.root)
    (dead : (m.obj? firstObject).all Obj.live = false) : ¬ MemberRetained m n t p := by
  intro kept
  unfold MemberRetained at kept
  rw [hp] at kept
  change ObjectRetained m n firstObject at kept
  have h := kept.1
  rw [dead] at h
  cases h

/-- Only the sibling changes `b`: compare through its releasing step. -/
theorem at_b {s t : Store} {p : Place} (hp : p.root = JoinHandle.other.root)
    (se : s.rootExists JoinHandle.other.root = (mach releaseS).store.rootExists JoinHandle.other.root)
    (sr : s.root? JoinHandle.other.root = (mach releaseS).store.root? JoinHandle.other.root)
    (te : (mach relBeforeS).store.rootExists JoinHandle.other.root = t.rootExists JoinHandle.other.root)
    (tr : (mach relBeforeS).store.root? JoinHandle.other.root = t.root? JoinHandle.other.root)
    (kept : PlaceAgrees (mach relBeforeS).store (mach releaseS).store p) : PlaceAgrees s t p :=
  PlaceFrame.chain (at_root hp se sr) (PlaceFrame.chain (agrees_symm kept) (at_root hp te tr))

theorem sibling_outside (y : StrandId) (h : y.isPrefixOf siblingId = false) :
    ¬ y <+: (mach relBeforeS).originOf (StepSource.strand siblingId).concerns := by
  apply not_prefix
  have e : (mach relBeforeS).originOf siblingId = siblingId := by decide +kernel
  show y.isPrefixOf ((mach relBeforeS).originOf siblingId) = false
  rw [e]
  exact h

/-! ## Positions -/

theorem starter_birth {m : Machine Pt} (reach : Reaches prog takeEnv (mach outerS) m) :
    MemberStart prog takeEnv m starterId starterKey (mach outerS) :=
  ⟨mach bornS, [], reaches_mach some_born, born_step, reach, by decide +kernel, by decide +kernel, rfl⟩

theorem starter_control : MemberControl (mach outerS) (mach outerS) starterAt starterAt :=
  control_of (by decide +kernel)

/-- The starter's paused position: at its birth, before the launching row. -/
theorem paused :
    MemberPosition prog takeEnv site.before starterId starterKey site.starter (mach outerS)
      (mach outerS) where
  birth := starter_birth (.refl _)
  alone := .refl _
  strand := starterAt_eq
  id := starter_id
  counts := fun _ _ => rfl
  control := ⟨starterAt, starterAt_eq, starter_control, fun p _ _ => PlaceFrame.same _ p⟩

theorem child_birth : MemberStart prog takeEnv (mach readyS) childId childKey (mach innerS) :=
  ⟨mach outerS, starterId, reaches_mach some_outer, inner_step, inner_ready, by decide +kernel,
    by decide +kernel, rfl⟩

theorem child_control : MemberControl (mach readyS) childEnd childAt childEndAt :=
  control_of (by decide +kernel)

/-- The child's frozen value differs only because it ended the last handle;
`b` differs only because the sibling ended it. -/
theorem child_stores : onlyTwo (mach readyS).store childEnd.store = true := by decide +kernel

theorem child_b {p : Place} (hp : p.root = JoinHandle.other.root)
    (outside : OutsidePreserves prog takeEnv (mach innerS) (mach readyS) childId p) :
    PlaceAgrees (mach readyS).store childEnd.store p :=
  at_b hp (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (outside _ _ _ inner_relBefore release_step release_ready (sibling_outside childId (by decide)))

/-- The completed child at the ready join, compared with its run alone. -/
theorem child_position :
    MemberPosition prog takeEnv (mach readyS) childId childKey childAt (mach innerS) childEnd where
  birth := child_birth
  alone := child_alone
  strand := childAt_eq
  id := by decide +kernel
  counts := counts_of (by decide +kernel)
  control := by
    refine ⟨childEndAt, childEndAt_eq, child_control, ?_⟩
    intro p kept outside
    rcases two_cases child_stores p with same | frozen | hb
    · exact same
    · exact absurd kept (not_retained frozen dead_ready)
    · exact child_b hb outside

/-! ## The join -/

theorem ready_mode : readyAt.mode = .joining [childId] [] (1, 1) := mode_joining (by decide +kernel)

theorem ready_same : (mach innerS).strand? starterId = some readyAt := by
  rw [strandOf_eq (m := mach innerS) (y := starterId) (by decide +kernel)]
  exact congrArg some (eq_of_sameStrand (by decide +kernel))

theorem ready_waiting :
    MemberWaiting prog takeEnv (mach readyS) starterId starterKey readyAt site [childId]
      (mach outerS) where
  launch := site_occurs inner_ready
  paused := ⟨mach outerS, paused⟩
  current := readyAt_eq
  waiting := ready_mode
  pending := List.isEmpty_iff.mp (by decide +kernel)
  same := ready_same
  children := by
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨childAt, childKey, childAt_eq, by decide +kernel, by decide +kernel,
      fun _ => ⟨childEnd, child_position⟩⟩

theorem ready_join :
    JoinReady prog takeEnv (mach readyS) starterId starterKey readyAt site [childId] (mach outerS) where
  member := by decide +kernel
  taken := rfl
  live := by decide +kernel
  wait := ready_waiting
  running := by decide +kernel
  ready := by decide +kernel
  targets := fun _ used => absurd used (MemberSite.uses_none rfl)

/-- The starter alone launches its child as a frame above its own, at the
point after the site. -/
theorem launch : JoinLaunch site [childId] (mach outerS) soloLaunch where
  size := by rw [entries_eq]; rfl
  distinct := by decide
  stack := by
    refine ⟨launchAt, [childFrame], [], starter_frames, by rw [site_id]; exact launchAt_eq,
      by decide +kernel, eq_of_sameReach (by decide +kernel), mode_run (by decide +kernel),
      List.isEmpty_iff.mp (by decide +kernel), by decide +kernel, rfl, ?_⟩
    intro j z entry args hz he
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
      subst hz
      rw [entries_eq] at he
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      have e₁ : entry = theEntry.1 := by rw [he]
      have e₂ : args = theEntry.2 := by rw [he]
      subst e₁ e₂
      refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        ⟨childBorn, childBorn_eq, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, List.isEmpty_iff.mp (by decide +kernel),
          (List.isEmpty_iff.mp (by decide +kernel)).trans (List.isEmpty_iff.mp (by decide +kernel)).symm,
          mode_run (by decide +kernel), by decide +kernel, by decide +kernel,
          by decide +kernel⟩, ?_⟩
      intro name _
      exact ⟨bindings_of (by decide +kernel) name, bindings_of (by decide +kernel) name⟩
    · simp at hz
  counts := counts_of (by decide +kernel)

theorem available : JoinAvailable prog takeEnv anyValue (mach readyS) starterId readyAt site [childId] where
  live := by decide +kernel
  resources := by decide +kernel
  current := readyAt_eq
  id := by decide +kernel
  running := by decide +kernel
  pending := List.isEmpty_iff.mp (by decide +kernel)
  waiting := ready_mode
  frame := ⟨[], by decide +kernel⟩
  reach := eq_of_sameReach (by decide +kernel)
  apart := fun _ _ used => absurd used (MemberSite.uses_none rfl)
  targets := fun _ used => absurd used (MemberSite.uses_none rfl)
  entries := fun _ used => absurd used (MemberSite.uses_none rfl)
  joined := fun x mem => by simp [site, joinedParts] at mem
  idle := fun x in_ => absurd in_ (by simp [site])
  children := by
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨childAt, childKey, childEnd, by decide +kernel, by decide +kernel,
      by decide +kernel, child_position, fun x hcl => by simp [site] at hcl⟩

/-- The committed join is the reduction `memberJoinReduce` describes. -/
theorem reduced : ∃ t, JoinReduced prog takeEnv anyValue (mach readyS) starterId readyAt site [childId] (mach joinedS) t := by
  obtain ⟨raw, t, hraw, red⟩ :=
    memberJoinReduce Script Pt prog takeEnv anyValue (mach readyS) starterId readyAt site [childId] available
  have e : stepBy prog takeEnv (mach readyS) starterId = some (commit raw []) := by
    unfold stepBy
    rw [hraw]
    rfl
  rw [ready_step, Option.some.injEq] at e
  rw [e]
  exact ⟨t, red⟩

/-! ## The replay of the child on the starter's stack -/

theorem replay_input :
    JoinReplayInput prog takeEnv anyValue site [childId] soloLaunch childId (mach innerS).store
      childEnd soloLaunch launchAt [resumeFrame] where
  child := List.mem_singleton_self _
  legal := ⟨Or.inl rfl, fun x hcl => by simp [site] at hcl⟩
  isolated := child_alone
  complete := ⟨childEndAt, childEndAt_eq, by decide +kernel⟩
  earlier := .refl _
  running := ⟨by rw [site_id]; exact launchAt_eq, mode_run (by decide +kernel),
    List.isEmpty_iff.mp (by decide +kernel), by decide +kernel, eq_of_sameReach (by decide +kernel)⟩
  frame := ⟨by simp, childBorn, childFrame, childBorn_eq, by decide +kernel, by decide +kernel⟩
  counts := counts_of (by decide +kernel)
  arguments := ⟨by decide +kernel, fun name _ => bindings_of (by decide +kernel) name⟩
  copies := fun _ used => absurd used (MemberSite.uses_none rfl)
  places := fun i e a hi he hk _ _ _ => accesses_of (by decide +kernel) hi he hk

theorem replayed :
    JoinReplayed prog takeEnv site childId childEnd soloLaunch launchAt [resumeFrame] soloResumed where
  path := by rw [site_id]; exact solo_resumed
  stack := ⟨soloAt.steps, by
    rw [site_id, soloAt_eq]
    exact congrArg some (eq_of_sameStrand (by decide +kernel))⟩
  acts := acts_without (by decide +kernel)
  dropped := no_bindings (by decide +kernel)
  isolated := only_first_under (by decide +kernel)
  entry := only_first_under (by decide +kernel)
  observed := fun _ _ hp _ _ _ _ =>
    PlaceFrame.agrees_observe (agree_except (x := (childId, 0)) (by decide +kernel) hp)
  counts := counts_split (by decide +kernel)
  targets := fun _ used => absurd used (MemberSite.uses_none rfl)
  present := fun _ used => absurd used (MemberSite.uses_none rfl)
  other := by
    intro t _ p _ hp _
    refine ⟨fun _ => agree_except (by decide +kernel) hp, ?_⟩
    intro i e a hi he hk _ hw hc
    obtain ⟨name, root⟩ := writes_in (x := (childId, 0)) (by decide +kernel) hi he hk hw hc
    exact absurd root (hp name)
  born := objects_under (by decide +kernel)
  words := fun o _ _ => by
    have h := (agree_except (s := soloLaunch.store) (t := soloResumed.store) (x := (childId, 0))
      (by decide +kernel) (p := ⟨.word o, []⟩) (fun name => by simp)).2 ⟨.word o, []⟩
      (by simp [Place.covers])
    simpa [Store.get?] using h.symm
  untouched := by
    intro p ord _ _ _
    exact agree_except (x := (childId, 0)) (by decide +kernel) (OrdinaryRoot.not_binding ord _)
  written := by
    intro p ord _ _ i e a hi he hk _ hw hc
    obtain ⟨name, root⟩ := writes_in (x := (childId, 0)) (by decide +kernel) hi he hk hw hc
    exact absurd root (OrdinaryRoot.not_binding ord (childId, 0) name)

/-! ## The comparison by lifetime resumes -/

/-- The starter's frame after the join. -/
def resumedFrame : Frame Pt := resumedAt.frames.headD noFrame

theorem resumed_stores : onlyTwo (mach joinedS).store soloResumed.store = true := by decide +kernel

theorem resumes : MemberResume prog takeEnv starterId starterKey site (mach outerS) (mach joinedS) := by
  intro start pos
  obtain ⟨before, s, init, born, toBirth, fresh, member, taken⟩ := pos.birth
  have toRelease : Reaches prog takeEnv start (mach relBeforeS) := reaches_append toBirth outer_relBefore
  refine ⟨resumedAt, soloResumed, ?_, by decide +kernel,
    ⟨soloLaunch, solo_launch, alone_weaken (fun _ _ => trivial) solo_resumed⟩,
    resumedFrame, [], by decide +kernel, by decide +kernel⟩
  refine {
    birth := ⟨before, s, init, born, reaches_append toBirth outer_joined, fresh, member, taken⟩
    alone := alone_append pos.alone
      (.step _ _ _ trivial solo_launch (alone_weaken (fun _ _ => trivial) solo_resumed))
    strand := resumedAt_eq
    id := by decide +kernel
    counts := counts_of (by decide +kernel)
    control := ⟨soloAt, soloAt_eq, control_of (by decide +kernel), ?_⟩ }
  intro p kept outside
  rcases two_cases resumed_stores p with same | frozen | hb
  · exact same
  · exact absurd kept (not_retained frozen dead_joined)
  · exact at_b hb (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (outside _ _ _ toRelease release_step release_joined (sibling_outside starterId (by decide)))

/-! ## The comparison by need, before #1131 -/

namespace Old
variable {C P Q : Type} [Code C P]

/-- `MemberStorage` as it was: a frozen object counts only where a frame of the
strand can select its handle. -/
def Storage (n : Machine P) (t : Strand P) (p : Place) : Prop :=
  match p.root with
  | .frozen o => ∃ f ∈ t.frames, SelectsHandle (fun _ => False) n.store t f (fun _ => True) o
  | _ => MemberStorage n t p

/-- `MemberPosition` as it was: protected storage chosen by `Storage`. -/
structure Position (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (start n : Machine P) : Prop where
  birth : MemberStart c env m y k start
  alone : StepsAlone c env.solo y (fun _ => True) start n
  strand : m.strand? y = some st
  id : st.id = y
  counts : ∀ o, y <+: o → m.counts o = n.counts o
  control : ∃ t, n.strand? y = some t ∧ MemberControl m n st t ∧
    ∀ p, Storage n t p → OutsidePreserves c env start m y p →
      PlaceAgrees m.store n.store p

/-- `MemberWaiting` as it was, over the old positions. -/
structure Waiting (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (n : Machine P) : Prop where
  launch : b.Occurs c env m
  paused : ∃ start, Position c env b.before y k b.starter start n
  current : m.strand? y = some st
  waiting : st.mode = .joining ids b.cells b.next
  pending : st.pending = []
  same : b.start.strand? y = some st
  children : ∀ z ∈ ids, ∃ child key, m.strand? z = some child ∧
    (z, key) ∈ b.start.members ∧ (z, key) ∉ b.before.members ∧
    (child.completed = true → ∃ u, Position c env m z key child b.start u)

/-- `MemberResume` as it was, over the old positions. -/
def Resume (c : C) (env : Env) (y : StrandId) (k : MemberKey)
    (b : MemberSite P) (n next : Machine P) : Prop :=
  ∀ start, Position c env b.before y k b.starter start n →
    ∃ t u, Position c env next y k t start u ∧ t.completed = false ∧
      (∃ after, stepBy c env.solo n y = some after ∧
        StepsAlone c env.solo y (fun _ => True) after u) ∧
      ∃ f fs, t.frames = f :: fs ∧ f.point = b.next

/-- `MemberJoinTransfers` as it was, over the old waiting and resume. -/
def JoinTransfers : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (m : Machine P), MemberFacts c env J V den T m →
    ∀ y k st b ids n, (y, k) ∈ m.members → k.taken = true → m.ended = none →
      Waiting c env m y k st b ids n → st.completed = false →
      waitingAtJoin m ids = none → TargetsProtected c env m y b →
      MemberStepResult c env m y (Resume c env y k b n)

end Old

theorem no_storage {n : Machine Pt} {t : Strand Pt} {p : Place} (hp : p.root = objectValue.root)
    (frames : t.frames = []) : ¬ Old.Storage n t p := by
  intro h
  unfold Old.Storage at h
  rw [hp] at h
  change ∃ f ∈ t.frames, SelectsHandle (fun _ => False) n.store t f (fun _ => True) firstObject at h
  obtain ⟨f, hf, _⟩ := h
  rw [frames] at hf
  cases hf

theorem old_paused :
    Old.Position prog takeEnv site.before starterId starterKey site.starter (mach outerS)
      (mach outerS) where
  birth := starter_birth (.refl _)
  alone := .refl _
  strand := starterAt_eq
  id := starter_id
  counts := fun _ _ => rfl
  control := ⟨starterAt, starterAt_eq, starter_control, fun p _ _ => PlaceFrame.same _ p⟩

/-- The returned child has no frame, so the old comparison skips its
frozen value. -/
theorem old_child :
    Old.Position prog takeEnv (mach readyS) childId childKey childAt (mach innerS) childEnd where
  birth := child_birth
  alone := child_alone
  strand := childAt_eq
  id := by decide +kernel
  counts := counts_of (by decide +kernel)
  control := by
    refine ⟨childEndAt, childEndAt_eq, child_control, ?_⟩
    intro p kept outside
    rcases two_cases child_stores p with same | frozen | hb
    · exact same
    · exact absurd kept (no_storage frozen (by decide +kernel))
    · exact child_b hb outside

theorem old_waiting :
    Old.Waiting prog takeEnv (mach readyS) starterId starterKey readyAt site [childId]
      (mach outerS) where
  launch := site_occurs inner_ready
  paused := ⟨mach outerS, old_paused⟩
  current := readyAt_eq
  waiting := ready_mode
  pending := List.isEmpty_iff.mp (by decide +kernel)
  same := ready_same
  children := by
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨childAt, childKey, childAt_eq, by decide +kernel, by decide +kernel,
      fun _ => ⟨childEnd, old_child⟩⟩

/-- Every step outside the starter, from its birth to the committed join,
keeps the frozen value: the walk tested each such step. -/
theorem frozen_outside :
    OutsidePreserves prog takeEnv (mach outerS) (mach joinedS) starterId objectValue := by
  intro u v src reach step rest outside
  have reached : Reaches prog takeEnv (Machine.start prog) u :=
    reaches_append (reaches_mach some_outer) reach
  have reachedV : Reaches prog takeEnv (Machine.start prog) v := reached.tail step
  have pre : u.trace.toList <+: joinTrace := prefix_of_reaches reached (.step _ _ _ src step rest)
  have kept := (node_parts (node_of reached pre)).2.2.2.2.2.2.2.2.2
  have big : ¬ u.trace.size < launchSize := by
    have h := (prefix_of_reaches (reaches_mach some_outer) reach).length_le
    simp only [Array.length_toList] at h
    unfold launchSize
    omega
  unfold frozenKept at kept
  simp only [Bool.or_eq_true, decide_eq_true_eq, big, false_or, List.all_eq_true] at kept
  have each := kept src (source_of_stepAt step)
  simp only [step, Bool.or_eq_true, Bool.not_eq_true'] at each
  have vpre : v.trace.toList.isPrefixOf joinTrace = true :=
    List.isPrefixOf_iff_prefix.mpr (prefix_of_reaches reachedV rest)
  rcases each with (np | under) | same
  · rw [vpre] at np
    cases np
  · exact absurd (List.isPrefixOf_iff_prefix.mp under) outside
  · exact PlaceFrame.by_root rfl (by simpa using same)

/-- Each machine of the starter's run alone after its launch is not at the
resumed frames while running, or its frame selects the object through `r`,
`b` holds the object's handle and its frozen value differs from the
committed join's. -/
def soloCheck (u : Machine Pt) : Bool :=
  (u.strand? starterId).all fun s =>
    s.frames != resumedAt.frames || s.completed ||
      (u.store.get? JoinHandle.other == some (.owned (.handle firstObject)) &&
        s.frames.any (fun f => u.store.root? (.binding f.act "r") == some (.ref JoinHandle.other)) &&
        u.store.get? objectValue != (mach joinedS).store.get? objectValue)

theorem solo_checked : soloWalk prog takeEnv.solo starterId soloCheck 12 soloLaunch = true := by
  decide +kernel

theorem solo_facts {u : Machine Pt} {s : Strand Pt} (h : soloCheck u = true)
    (present : u.strand? starterId = some s) (frames : s.frames = resumedAt.frames)
    (running : s.completed = false) :
    u.store.get? JoinHandle.other = some (.owned (.handle firstObject)) ∧
      (∃ f ∈ resumedAt.frames, u.store.root? (.binding f.act "r") = some (.ref JoinHandle.other)) ∧
      u.store.get? objectValue ≠ (mach joinedS).store.get? objectValue := by
  unfold soloCheck at h
  rw [present] at h
  simp only [Option.all_some] at h
  rw [frames, running] at h
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
    bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The resumed frame selects the frozen object through `r` and `b`. -/
theorem storage_of {u : Machine Pt} {s : Strand Pt} {f : Frame Pt} (frame : f ∈ s.frames)
    (refers : u.store.root? (.binding f.act "r") = some (.ref JoinHandle.other))
    (has : u.store.get? JoinHandle.other = some (.owned (.handle firstObject))) :
    Old.Storage u s objectValue := by
  refine ⟨f, frame, .selected (p := JoinHandle.other) trivial ?_ has ?_ (.inl ⟨([], 0), "b", rfl⟩)⟩
  · intro _ _ _
    exact .inr (.inr ⟨u.store, by simp, "r", .ref JoinHandle.other, refers, JoinHandle.other,
      by decide, by decide⟩)
  · simp [Held.handleList, Owned.handles]

/-- No machine of the starter's run alone matches the committed join at
the frozen value, which the old comparison requires. -/
theorem mismatch {u : Machine Pt} (alone : StepsAlone prog takeEnv.solo starterId (fun _ => True) soloLaunch u)
    {s : Strand Pt} (present : u.strand? starterId = some s)
    (control : MemberControl (mach joinedS) u resumedAt s) (running : resumedAt.completed = false) :
    Old.Storage u s objectValue ∧
      (mach joinedS).store.get? objectValue ≠ u.store.get? objectValue := by
  have frames : s.frames = resumedAt.frames := control.1.symm
  obtain ⟨has, ⟨f, hf, refers⟩, differs⟩ :=
    solo_facts (soloWalk_alone alone solo_checked) present frames (control.2.1.symm.trans running)
  exact ⟨storage_of (frames ▸ hf) refers has, fun e => differs e.symm⟩

/-- The comparison by need at the join of the example contradicts itself. -/
theorem old_fails : ¬ Old.JoinTransfers := by
  intro old
  have result := old Script Pt Path' prog takeEnv judges caseViews casePlaces anyValue (mach readyS)
    readyFacts starterId starterKey readyAt site [childId] (mach outerS) ready_join.member rfl
    ready_join.live old_waiting ready_join.running ready_join.ready ready_join.targets
  have resume : Old.Resume prog takeEnv starterId starterKey site (mach outerS) (mach joinedS) :=
    result.preserved ready_step
  obtain ⟨t, u, pos, running, ⟨after, launched, alone⟩, _⟩ := resume (mach outerS) old_paused
  rw [solo_launch] at launched
  obtain rfl : soloLaunch = after := Option.some.inj launched
  have ht : t = resumedAt := Option.some.inj (pos.strand.symm.trans resumedAt_eq)
  subst ht
  obtain ⟨s, present, control, compare⟩ := pos.control
  obtain ⟨storage, differs⟩ := mismatch alone present control running
  exact differs ((compare objectValue storage frozen_outside).2 objectValue (by decide))

#print axioms paused
#print axioms child_position
#print axioms ready_join
#print axioms launch
#print axioms available
#print axioms reduced
#print axioms replay_input
#print axioms replayed
#print axioms resumes
#print axioms old_fails

end Probe.JoinHandleProof
