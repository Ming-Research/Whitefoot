import Whitefoot.ConcurrencyProof.ChildQueue

/-! # The accesses of a child's run at frozen values and words (#1600)

The run of a member alone from its actual launch accesses the root of a
frozen value or of a word in only these ways, apart from the consumption by
which an object's release takes the root: a read of a frozen value that lives
at the step that reads it, a read or claim of a word or a write that creates
an object, both of an object born in the member's subtree. The consumption is
the release step that the member's own end of life queued, which
`Machine.objectReleaseAt` marks.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ChildEvents

open ReplaySides

variable {C P Q : Type} [Code C P] {c : C}

/-- A clean root is the root an object's cleanup is owed. -/
theorem clean_cleanup {m : Machine P} {p : Place} (h : OtherStep.Clean m p) :
    ∃ o, m.cleanupObject? p = some o ∧
      (p.root = Root.state o ∨ p.root = Root.frozen o ∨ p.root = Root.word o) := by
  obtain ⟨i, a, ha, da, za, rfl⟩ := h
  refine ⟨i, ?_, ?_⟩
  · cases hk : a.kind <;> simp [Machine.cleanupObject?, ObjKind.root, ha, da, za, hk]
  · cases hk : a.kind <;> simp [ObjKind.root, hk]

theorem cleanup_clean {m : Machine P} {p : Place} {o : ObjId} (h : m.cleanupObject? p = some o) :
    OtherStep.Clean m p := by
  have h' : (m.cleanupObject? p).isNone = false := by rw [h]; rfl
  unfold Machine.cleanupObject? at h'
  split at h' <;> try contradiction
  all_goals
    rename_i i _
    split at h' <;> try contradiction
    rename_i ok
    cases e : m.obj? i with
    | none => simp [e] at ok
    | some a =>
      simp [e] at ok
      exact ⟨i, a, e, ok.1.1, ok.1.2, ok.2⟩

theorem clean_life {m n : Machine P} (h : OtherStep.Life m n) {p : Place}
    (hp : OtherStep.Clean m p) : OtherStep.Clean n p := by
  obtain ⟨i, a, ha, da, za, rfl⟩ := hp
  have g := h i
  rw [ha] at g
  cases hb : n.obj? i with
  | none => rw [hb] at g; contradiction
  | some b =>
    rw [hb] at g
    exact ⟨i, b, hb, g.2.2.1 da, g.2.1 za, by rw [g.1]⟩

theorem root_obj_eq {r : Root} {a b : ObjId}
    (h : r = Root.state a ∨ r = Root.frozen a ∨ r = Root.word a)
    (h' : r = Root.state b ∨ r = Root.frozen b ∨ r = Root.word b) : a = b := by
  rcases h with e | e | e <;> rcases h' with e' | e' | e' <;> rw [e] at e' <;>
    first | exact Root.state.inj e' | exact Root.frozen.inj e' | exact Root.word.inj e' | cases e'

theorem cleanup_life {m n : Machine P} {p : Place} {o : ObjId} (rel : OtherStep.Life m n)
    (hc : m.cleanupObject? p = some o) : n.cleanupObject? p = some o := by
  have clean := cleanup_clean hc
  obtain ⟨o', hc', hr'⟩ := clean_cleanup (clean_life rel clean)
  obtain ⟨o2, hc2, hr2⟩ := clean_cleanup clean
  rw [hc] at hc2
  have e2 : o2 = o := (Option.some.inj hc2).symm
  subst e2
  have e3 := root_obj_eq hr' hr2
  subst e3
  exact hc'

theorem objectReleaseAt_of {m : Machine P} {i : Nat} {s : StrandId} {p : Place}
    {origin : StrandId} {o : ObjId}
    (hev : m.trace[i]? = some ⟨s, EvKind.access ⟨.consume, p, false, false⟩, origin, false⟩)
    (hc : m.cleanupObject? p = some o)
    (hf : (m.trace.toList.take i).reverse.find? (fun e => e.strand == s) =
      some ⟨s, EvKind.endOfLife o false, origin, false⟩) :
    m.objectReleaseAt i = true := by
  unfold Machine.objectReleaseAt
  rw [hev]
  simp [hc, hf]

theorem objectReleaseAt_cases {m : Machine P} {i : Nat} (h : m.objectReleaseAt i = true) :
    ∃ s p origin o,
      m.trace[i]? = some ⟨s, EvKind.access ⟨.consume, p, false, false⟩, origin, false⟩ ∧
      m.cleanupObject? p = some o ∧
      (m.trace.toList.take i).reverse.find? (fun e => e.strand == s) =
        some ⟨s, EvKind.endOfLife o false, origin, false⟩ := by
  unfold Machine.objectReleaseAt at h
  cases hev : m.trace[i]? with
  | none => rw [hev] at h; simp at h
  | some ev =>
    rw [hev] at h
    obtain ⟨s, kind, origin, host⟩ := ev
    cases kind <;> try (simp at h; done)
    rename_i a
    obtain ⟨ak, place, claim, upd⟩ := a
    cases ak <;> try (simp at h; done)
    cases claim <;> try (simp at h; done)
    cases upd <;> try (simp at h; done)
    cases host <;> try (simp at h; done)
    try dsimp only at h
    cases hc : m.cleanupObject? place with
    | none => rw [hc] at h; simp at h
    | some o =>
      rw [hc] at h
      exact ⟨s, place, origin, o, hev, hc, by simpa using h⟩

/-- A consumption flagged as an object's release stays flagged. -/
theorem flag_step {env' : Env} {x x' : Machine P} {s : StrandId} {i : Nat}
    (inv : OtherStep.Inv x) (fi : FrameStep.Inv x) (step : stepBy c env' x s = some x')
    (h : x.objectReleaseAt i = true) : x'.objectReleaseAt i = true := by
  obtain ⟨s', p, origin, o, hev, hc, hf⟩ := objectReleaseAt_cases h
  have rel := OtherStep.Inv.step (c := c) (src := .strand s) inv step
  have fr := FrameStep.stepAt_rel (c := c) (src := .strand s) fi step
  obtain ⟨more, tr⟩ := fr.trace
  have lt : i < x.trace.size := (Array.getElem?_eq_some_iff.mp hev).1
  have le : i ≤ x.trace.toList.length := by simpa using Nat.le_of_lt lt
  have hev' : x'.trace[i]? =
      some ⟨s', EvKind.access ⟨.consume, p, false, false⟩, origin, false⟩ := by
    rw [← Array.getElem?_toList, ← tr, List.getElem?_append_left (by simpa using lt),
      Array.getElem?_toList]
    exact hev
  have hf' : (x'.trace.toList.take i).reverse.find? (fun e => e.strand == s') =
      some ⟨s', EvKind.endOfLife o false, origin, false⟩ := by
    rw [← tr, List.take_append_of_le_length le]
    exact hf
  exact objectReleaseAt_of hev' (cleanup_life rel.life hc) hf'

/-- The events a step appends after the trace the step starts from. -/
theorem appended_at {l r : List Event} {n : Nat} (hn : l.length = n) {ev : Event} {es : List Event}
    (h : r = ev :: es) {i : Nat} {e : Event} (le : n ≤ i) (seen : (l ++ r)[i]? = some e) :
    (i = n ∧ e = ev) ∨ (n < i ∧ e ∈ es) := by
  subst h
  obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
  rw [List.getElem?_append_right (by omega)] at seen
  have e1 : n + j - l.length = j := by omega
  rw [e1] at seen
  cases j with
  | zero =>
    simp at seen
    exact .inl ⟨rfl, seen.symm⟩
  | succ j =>
    right
    have h2 : es[j]? = some e := by simpa using seen
    exact ⟨by omega, List.mem_of_getElem? h2⟩

theorem afterRow_events (x : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    Adds (fun k => k ∈ evs.map RowEvent.toEvKind) x (x.afterRow s store evs) := by
  unfold Machine.afterRow
  refine Adds.claims (Adds.emit (Adds.store (Adds.refl x) store) ?_) _
  intro k hk
  exact hk

/-- The accesses one step of a member makes at a frozen value's or a word's
root: of an object born in the member's subtree, a read of a frozen value that
lives at the machine the step is taken from, or the consumption that releases
the object's root, which `objectReleaseAt` marks. -/
theorem stepClass {z : StrandId} {env env' : Env} {x x' : Machine P} (valid : Launch.Valid x)
    (inv : OtherStep.Inv x) (rows : SoloRow c env x z)
    (mode : ∀ t, x.strand? z = some t → t.mode = .run)
    (sh : ∀ t, x.strand? z = some t → Shape x t) (step : stepBy c env' x z = some x') :
    ∀ i e a o, x.trace.size ≤ i → x'.trace[i]? = some e → e.kind = EvKind.access a →
      (a.place.root = Root.frozen o ∨ a.place.root = Root.word o) →
      z <+: o.1 ∨ (a.kind = .read ∧ a.place.root = Root.frozen o ∧
        ∃ ob, x.obj? o = some ob ∧ ob.live = true) ∨ x'.objectReleaseAt i = true := by
  intro i e a o le seen kind hroot
  obtain ⟨t, u, ef, found, _, _, _, rfl, branch⟩ := stepSplit (c := c) mode step
  have tid : t.id = z := StepWalk.found_id found
  subst tid
  have shx := sh t found
  have tmem : t ∈ x.strands := List.mem_of_find?_eq_some found
  have rel := OtherStep.Inv.step (c := c) (src := .strand t.id) inv step
  have finish : ∀ {es : List Event}, u.trace.toList = x.trace.toList ++ es →
      (∀ e ∈ es, Fine t.id e.kind) → t.id <+: o.1 := by
    intro es tr each
    rcases traceAt tr seen with ⟨lt, _⟩ | ⟨ge, mem⟩
    · omega
    · exact (each e mem a o kind hroot).2
  rcases branch with ⟨p, rest, hp, raw⟩ | ⟨hp, raw⟩
  · cases p with
    | release q w =>
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i m' qs run
      cases raw
      obtain ⟨es, tr, nonacc⟩ := release_shape valid.record run
      have len : x.trace.toList.length = x.trace.size := by simp
      have seen' : m'.trace[i]? = some e := seen
      have at_i : (x.trace.toList ++ (⟨t.id, EvKind.access ⟨.consume, q, false, false⟩,
          x.originOf t.id, false⟩ :: es))[i]? = some e := by
        rw [← tr, ← Array.getElem?_toList]
        exact seen'
      rcases appended_at len rfl le at_i with ⟨hi, he⟩ | ⟨_, hmem⟩
      · subst he
        have ha : a = ⟨.consume, q, false, false⟩ := (EvKind.access.inj kind).symm
        subst ha
        have hroot' : q.root = Root.frozen o ∨ q.root = Root.word o := hroot
        have hord : ¬ OrdinaryRoot q.root := by
          rcases hroot' with e | e <;> rw [e] <;> simp [OrdinaryRoot]
        obtain ⟨o', hobj, hlast⟩ := shx.linked q w rest hp hord
        have eqo : o' = o := by
          rcases hobj with e | e <;> rcases hroot' with e2 | e2 <;> rw [e] at e2 <;>
            first | exact Root.frozen.inj e2 | exact Root.word.inj e2 | cases e2
        subst eqo
        have owed := inv.owes t tmem (Pending.release q w) (by rw [hp]; exact List.mem_cons_self)
        have clean : OtherStep.Clean x q := by
          rcases owed with clean | ⟨_, adm⟩
          · exact clean
          · exact absurd (admitted_ordinary adm) hord
        have clean' := clean_life rel.life clean
        obtain ⟨o3, hc3, hr3⟩ := clean_cleanup clean'
        have eq3 : o3 = o' := root_obj_eq hr3
          (hroot'.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e)))
        subst eq3
        right; right
        have org : x.originOf t.id = t.origin := by simp [Machine.originOf, found]
        rw [org] at seen'
        refine objectReleaseAt_of (s := t.id) (origin := t.origin) (p := q) ?_ hc3 ?_
        · exact seen'
        · have take_eq : m'.trace.toList.take i = x.trace.toList := by
            rw [tr, hi, ← len, List.take_left]
          show (m'.trace.toList.take i).reverse.find? _ = _
          rw [take_eq]
          exact hlast
      · exact Or.inl ((nonacc _ hmem a kind).elim)
    | endOfLife o' r =>
      have noRecv : ∀ o r', Pending.endOfLife o' r = Pending.endOfLife o r' → r' = none := by
        intro o2 r2 h
        cases h
        cases r with
        | none => rfl
        | some r0 => exact absurd (by rw [hp]; exact List.mem_cons_self) (shx.noRecv o' r0)
      have adds := pendingFine (z := t.id) noRecv (by intro p w h; cases h) raw
      obtain ⟨es, tr, each⟩ := adds
      exact Or.inl (finish tr each)
    | drop act =>
      have adds := pendingFine (z := t.id) (by intro o r h; cases h) (by intro p w h; cases h) raw
      obtain ⟨es, tr, each⟩ := adds
      exact Or.inl (finish tr each)
  · obtain ⟨f, fs, store, evs, ctl, frames, row, control⟩ := rowSplit (c := c) raw
    obtain ⟨calm, src, words, notEnd⟩ :=
      rows t f fs store evs ctl found (mode t found) hp frames row
    have hz : t.id <+: f.origin :=
      ((valid.strands t tmem).2 f (by rw [frames]; exact List.mem_cons_self)).2
    have first := afterRow_events x t.id store evs
    have second := controlFine (z := t.id) hz calm notEnd control
    have both : Adds (fun k => k ∈ evs.map RowEvent.toEvKind ∨ Fine t.id k) x u :=
      (first.mono (fun k hk => .inl hk)).trans (second.mono (fun k hk => .inr hk))
    obtain ⟨es, tr, each⟩ := both
    rcases traceAt tr seen with ⟨lt, _⟩ | ⟨ge, mem⟩
    · omega
    · rcases each e mem with hrow | hfine
      · have mem' : a ∈ RowEvent.accesses evs := by
          obtain ⟨re, hre, hk⟩ := List.mem_map.mp hrow
          cases re with
          | access a' v =>
            have eqa : a' = a := EvKind.access.inj (hk.trans kind)
            subst eqa
            exact List.mem_filterMap.mpr ⟨_, hre, rfl⟩
          | refBind r ts b =>
            have := hk.trans kind
            cases this
        have tame := execRow_tame (r := t.reach) (Code.rowAt c f.point f.act) row
          (acc := []) (fun a h => by simp [RowEvent.accesses] at h) a mem' o
        rcases hroot with rf | rw'
        · refine Or.inr (Or.inl ⟨tame.1 rf, rf, ?_⟩)
          exact handleLive src.2.2.1 mem' rf
        · have hsh : a.shared = true := by
            unfold Access.shared
            rw [rw']
            rcases tame.2 rw' with h | h <;> simp [h]
          have priv := words a mem' hsh
          obtain ⟨o', hr, hp'⟩ := privateWord_prefix priv
          rw [rw'] at hr
          cases hr
          exact Or.inl hp'
      · exact Or.inl (hfine a o kind hroot).2

/-- What the run of a member alone from its actual launch has kept at a
machine: the shape of its queue, and the accesses of its events so far. -/
def Classified (c : C) (env : Env) (z : StrandId) (start u : Machine P) : Prop :=
  (∀ t, u.strand? z = some t → Shape u t) ∧
  ∀ i e a o, start.trace.size ≤ i → u.trace[i]? = some e → e.kind = EvKind.access a →
    (a.place.root = Root.frozen o ∨ a.place.root = Root.word o) →
    z <+: o.1 ∨ (a.kind = .read ∧ a.place.root = Root.frozen o ∧
      ∃ xi, StepsAlone c env z (fun _ => True) start xi ∧
        ∃ ob, xi.obj? o = some ob ∧ ob.live = true) ∨ u.objectReleaseAt i = true

section Run

variable {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
  {env : Env} {m : Machine P} {b : MemberSite P} {z : StrandId} {key : MemberKey}

/-- Every machine of the run is classified. -/
theorem childClass (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none)
    (empty : ∀ t, b.start.strand? z = some t → t.pending = []) {x : Machine P}
    (path : StepsAlone c env.solo z (fun _ => True) b.start x) :
    Classified c env.solo z b.start x := by
  have birth := startOf occ starts
  have rows : ∀ u, StepsAlone c env.solo z (fun _ => True) b.start u → SoloRow c env u z :=
    fun u hu => (soloFacts facts birth live hu).rows
  suffices keep : ∀ u w, StepsAlone c env.solo z (fun _ => True) u w →
      StepsAlone c env.solo z (fun _ => True) b.start u →
      Classified c env.solo z b.start u → Classified c env.solo z b.start w by
    refine keep _ _ path (.refl _) ⟨fun t found => Shape.of_empty (empty t found), ?_⟩
    intro i e a o le seen
    exact absurd (Array.getElem?_eq_some_iff.mp seen).1 (by omega)
  intro u w steps
  induction steps with
  | refl => exact fun _ g => g
  | step a d w' _ move _ ih =>
    intro past good
    refine ih (past.trans (.step _ _ _ trivial move (.refl _))) ?_
    have here := soloFacts facts birth live past
    have running := PlaceSource.soloRunning occ starts rows past
    obtain ⟨sh, cls⟩ := good
    have news := stepClass here.valid here.inv here.rows running sh move
    have fr := FrameStep.stepAt_rel (c := c) (src := .strand z) here.frame move
    obtain ⟨more, tr⟩ := fr.trace
    refine ⟨shape_step here.valid.record here.rows running sh move, ?_⟩
    intro i e acc o le seen kind hroot
    rcases traceAt tr.symm seen with ⟨lt, old⟩ | ⟨ge, mem⟩
    · rcases cls i e acc o le old kind hroot with hA | ⟨hr, hroot', xi, p1, hl⟩ | hf
      · exact .inl hA
      · exact .inr (.inl ⟨hr, hroot', xi, p1, hl⟩)
      · exact .inr (.inr (flag_step here.inv here.frame move hf))
    · rcases news i e acc o ge seen kind hroot with hA | ⟨hr, hroot', ob, hob, hlive⟩ | hf
      · exact .inl hA
      · exact .inr (.inl ⟨hr, hroot', a, past, ob, hob, hlive⟩)
      · exact .inr (.inr hf)

/-- (#1600) An access of the child's run alone from its actual launch at a
frozen value's or a word's root, not the release of an object's root, is of
an object born in the child's subtree, or a read of a frozen value that lives
at a machine of the run. -/
theorem childObjectEvents (facts : MemberFacts c env J V den T m) (occ : b.Occurs c env m)
    (starts : b.Starts z key) (live : m.ended = none)
    (empty : ∀ t, b.start.strand? z = some t → t.pending = []) {x : Machine P}
    (path : StepsAlone c env.solo z (fun _ => True) b.start x) :
    ∀ i e a o, b.start.trace.size ≤ i → x.trace[i]? = some e → e.kind = EvKind.access a →
      x.objectReleaseAt i = false → (a.place.root = Root.frozen o ∨ a.place.root = Root.word o) →
      z <+: o.1 ∨ (a.kind = .read ∧ a.place.root = Root.frozen o ∧
        ∃ xi, StepsAlone c env.solo z (fun _ => True) b.start xi ∧
          ∃ ob, xi.obj? o = some ob ∧ ob.live = true) := by
  intro i e a o le seen kind rel hroot
  rcases (childClass facts occ starts live empty path).2 i e a o le seen kind hroot with h | h | h
  · exact .inl h
  · exact .inr h
  · rw [rel] at h
    cases h

end Run

end ChildEvents
end Kernel
