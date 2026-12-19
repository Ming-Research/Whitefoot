import Whitefoot.OwnProofs.RowEditAccess

/-!
# Part L4, block D, part 5c4d. The access proof

The proved walk (`RowEdit.rowEditWalk`) replays a resolved walk across one
access. This file derives its premises for the access of a `RowEditShares`
case and combines the conclusions.
-/

namespace Kernel.RowEditProof

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The data and hypotheses of one `RowEditShares` instance. -/
structure Case (d : RowRun C P Ty) where
  pre : List (Ev Ty)
  e : Ev Ty
  s : Store
  prior : List RowEvent
  G : TargetMap
  x : RowAccess d
  sa : SAccess Ty
  h : Holder Ty
  w : RowSelection Ty
  boundary : d.boundary pre s prior
  prefixFacts : d.prefixFacts pre s prior
  atEvent : x.atEvent pre e sa
  facts : x.factsAt sa
  popOnly : ∀ p dest, e = .pop p dest → sa.kind = .read ∨ sa.place = none
  compare : CompareAt d.context (d.R.val d.m d.f) d.m.store x.before d.f.act
  select : ∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧
    l.selectsUnder d.R.tc (d.R.val d.m d.f) x.before d.f.act G y ∧ x.access.place ∈ y.places
  roots : d.R.rootTy d.st.frames x.after = d.R.rootTy d.st.frames x.before
  noAtomic : ∀ n ∈ d.b.atomicBinders, x.access.place ≠ Place.binding d.f.act n
  shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
    (d.captures pre).input = true
  member : h ∈ (d.captures pre).input.holders
  survives : h ∈ (evStep d.context (d.captures pre).input e).1.holders
  valid : h.invalid = none
  named : h.name ∉ e.boundRefs
  witness : w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h

theorem lawful (d : RowRun C P Ty) : LawfulCells d.R.tc := by
  have all := d.reached.1
  unfold RealizesProgram at all
  exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

namespace Case

variable {d : RowRun C P Ty}

theorem ranges (k : Case d) : rangesWellFormed k.x.before = true := by
  obtain ⟨_, _, _, _, _, held, _⟩ := k.facts
  exact (Bool.and_eq_true_iff.mp held).2

theorem resolved (k : Case d) :
    .deref ∉ k.w.loc.known.steps ∧ k.w.loc.suffixResolved :=
  RowEdit.witness_resolved k.boundary.1 k.member k.witness.1.2.2.1

theorem node_at (d : RowRun C P Ty) :
    nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
  simp only [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, Option.bind_some, id, d.atNode]
  rfl

/-- The accepted program raises no rejection at the event. -/
theorem clean (k : Case d) : (evStep d.context (d.captures k.pre).input k.e).2 = [] := by
  obtain ⟨post, _, _, events, _⟩ := k.atEvent
  have ok := event_not_rejected d.reached.1.1 (node_at d) k.pre k.e post events
  rw [← (d.capturePositions k.pre).2.2.1] at ok
  exact ok

/-- An end take ends every reference into its window's filled slots, whatever
location a surviving reference was formed at [OP-10]. -/
theorem pop (k : Case d) :
    ∀ p dest, k.e = .pop p dest → ∀ l ∈ resolve (d.captures k.pre).input p, ∀ t,
      d.b.placeTy d.R.tc p = some t →
      atOrAbove k.w.loc l = true ∨
        overlapsLoc d.R.tc d.context.proves k.w.loc (l.extend [.part t .filled]) = false := by
  intro p dest he l hl t ht
  have ok := k.clean
  rw [he] at ok
  have checked : accessRejection d.context (d.captures k.pre).input p = none := by
    cases hr : accessRejection d.context (d.captures k.pre).input p with
    | none => rfl
    | some r => simp [evStep, popStep, hr] at ok
  have kept : k.h ∈ (evStep d.context (d.captures k.pre).input (.pop p dest)).1.holders := by
    rw [← he]
    exact k.survives
  exact RowEditAccess.pop_survives d.context (d.captures k.pre).input p dest k.h t k.valid checked ht
    kept l hl k.w.loc k.witness.1.2.2.1

end Case

/-- What an event's judgment answers for one location of a static access and
one reference that survives it: the test of a write (a marked take included)
and of a consumption, or the cases where it asks no question, a place of a
primitive type that is no measure, and a whole binding with no own-mode
declaration or a primitive one. -/
def Answers (c : Ctx Ty) (h : Holder Ty) (sa : SAccess Ty) (l' : Loc Ty) : Prop :=
  ((sa.kind = .write ∨ (sa.kind = .consume ∧ sa.updateTarget = true)) →
    (∀ l ∈ h.targets, mayProperPrefix c.tc c.proves l' l = false) ∨
    (∃ (p : RPlace Ty) (t : Ty), sa.place = some p ∧ c.body.placeTy c.tc p = some t ∧
      c.tc.primitive t = true ∧ ∀ i, p.steps.getLast? ≠ some (.measure i)) ∨
    (∃ y, sa.place = none ∧ l' = bindingLoc y ∧
      ((∀ t, c.body.decl? y ≠ some (t, .own)) ∨
        ∃ t, c.body.decl? y = some (t, .own) ∧ c.tc.primitive t = true))) ∧
  ((sa.kind = .consume ∧ sa.updateTarget = false) →
    ∀ l ∈ h.targets, mayPrefixOrSelf c.tc c.proves l' l = false)

/-- The type of a binding of the running activation is the type of its own-mode declaration. -/
theorem rootTy_own (d : RowRun C P Ty) (s : Store) {y : String} {t : Ty}
    (decl : d.b.decl? y = some (t, .own)) :
    d.R.rootTy d.st.frames s (.binding d.f.act y) = some t := by
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, decl]

/-- A binding that is no own-mode declaration of the activation has no type from its root. -/
theorem rootTy_none (d : RowRun C P Ty) (s : Store) {y : String}
    (decl : ∀ t, d.b.decl? y ≠ some (t, .own)) :
    d.R.rootTy d.st.frames s (.binding d.f.act y) = none := by
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  cases hd : d.b.decl? y with
  | none => simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd]
  | some pr =>
    obtain ⟨t, m⟩ := pr
    cases m with
    | own => exact absurd hd (decl t)
    | ref => simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd]

/-- The access's tests, bindings and classification give `RowEditShares` through the proved walk.
The pop clause is the other input. -/
theorem assemble (walk : RowEditWalk) {d : RowRun C P Ty} (k : Case d)
    (tests : keepsTests d.strand (d.m.originOf d.strand) k.x.access k.w = true)
    (binds : RowEdit.bindingsKept d.f.act k.h.name k.w.loc.root k.x.access)
    (slots : slotWordsKept d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before) k.x.access k.w = true)
    (classified : RowEdit.classified d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before) k.x.access
      (k.w.loc.storageStep d.R.tc (d.R.val d.m d.f) k.x.before d.f.act k.G))
    (pop : ∀ p dest, k.e = .pop p dest → ∀ l ∈ resolve (d.captures k.pre).input p, ∀ t,
      d.b.placeTy d.R.tc p = some t →
      atOrAbove k.w.loc l = true ∨
        overlapsLoc d.R.tc d.context.proves k.w.loc (l.extend [.part t .filled]) = false) :
    k.x.Keeps k.h k.w ∧
      k.w.observations d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.before k.x.after k.x.access ∧
      (∀ p dest, k.e = .pop p dest → ∀ l ∈ resolve (d.captures k.pre).input p, ∀ t,
        d.b.placeTy d.R.tc p = some t →
        atOrAbove k.w.loc l = true ∨
          overlapsLoc d.R.tc d.context.proves k.w.loc (l.extend [.part t .filled]) = false) ∧
      k.w.Witness d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.after (d.R.rootTy d.st.frames k.x.after) d.b k.h := by
  obtain ⟨noDeref, suffix⟩ := k.resolved
  have step := walk P Ty d.R.tc (d.R.val d.m d.f) (d.R.rootTy d.st.frames k.x.before) d.b d.f.act d.strand
    (d.m.originOf d.strand) d.st.reach k.x.row k.x.next k.x.before k.x.after k.x.access k.x.added k.h k.w
    (lawful d) k.ranges k.x.advance noDeref binds tests
  obtain ⟨kept, observed, witness⟩ := step.2 k.G k.witness suffix classified
  exact ⟨by simp only [RowAccess.Keeps, keepsAccess, Bool.and_eq_true]; exact ⟨⟨tests, kept⟩, slots⟩, observed, pop,
    by rw [k.roots]; exact witness⟩


namespace Case

variable {d : RowRun C P Ty}

/-- The tests of the access from the answers of the event's judgment. -/
theorem tests_of (k : Case d)
    (answers : ∀ l' ∈ k.sa.locs, Answers d.context k.h k.sa l') :
    keepsTests d.strand (d.m.originOf d.strand) k.x.access k.w = true := by
  obtain ⟨l', xs, hl', hx, mem⟩ := k.select
  have matched := k.facts.2.1
  simp only [accessMatches, Bool.and_eq_true, beq_iff_eq] at matched
  have kind : k.x.access.kind = k.sa.kind := matched.1.1.1
  have mark : k.x.access.updateTarget = k.sa.updateTarget := matched.1.1.2
  obtain ⟨noDeref, suffix⟩ := k.resolved
  obtain ⟨y, hys, yt, yb, hy⟩ := RowEditAccess.selected_witness k.witness noDeref suffix
  obtain ⟨typedT, typedB⟩ := RowEditAccess.targets_typed (h := k.h) k.witness.1.2.1 k.witness.1.2.2.2.2.1
  have member : k.w.loc ∈ k.h.targets := k.witness.1.2.2.1
  have ans := answers l' hl'
  have writeLike : (k.x.access.kind = .write ∨
      (k.x.access.kind = .consume ∧ k.x.access.updateTarget = true)) →
      keepsTests d.strand (d.m.originOf d.strand) k.x.access k.w = true := by
    intro wl
    have swl : k.sa.kind = .write ∨ (k.sa.kind = .consume ∧ k.sa.updateTarget = true) := by
      rcases wl with h1 | ⟨h1, h2⟩
      · exact Or.inl (kind.symm.trans h1)
      · exact Or.inr ⟨kind.symm.trans h1, mark.symm.trans h2⟩
    have nr : (k.x.access.kind == .read) = false := by
      rcases wl with h1 | ⟨h1, _⟩ <;> simp [h1]
    have tests : (∀ q ∈ k.w.targets, machineRel.properPrefix k.x.access.place q = false) ∧
        ∀ b ∈ k.w.held.base, k.x.access.place.covers b = false := by
      rcases ans.1 swl with static | ⟨p, t, hp, ht, prim, nm⟩ | ⟨y0, hnone, hloc, cls⟩
      · exact RowEditAccess.write_tests k.compare hx hy yt yb (static _ member) mem
      · obtain ⟨sel, _, _, _, typed⟩ := k.facts.2.2.2.1 p hp
        simp only [RowEdit.editTyped, nr, Bool.false_eq_true, ite_false] at typed
        have addr : RowEdit.addressTy d.context.tc k.x.before (d.R.rootTy d.st.frames k.x.before)
            k.x.access.place = some t := by
          simpa [ht] using typed
        exact RowEditAccess.write_primitive (tc := d.R.tc) prim addr typedT typedB
      · subst hloc
        obtain ⟨walk, hwalk, conc⟩ := (RowComparison.selected hx).exactPath
        have hone : walk = Sel.one (Place.binding d.f.act y0) := by
          simp [bindingLoc, wholeOf, concretize, rootSel] at hwalk
          first | exact hwalk.symm | exact hwalk
        subst hone
        have hplaces : xs.places = [Place.binding d.f.act y0] := by
          simp only [Sel.matchesCapture, Bool.and_eq_true, beq_iff_eq] at conc
          exact conc.1
        have hplace : k.x.access.place = Place.binding d.f.act y0 := by
          rw [hplaces] at mem
          simpa using mem
        rcases cls with untyped | ⟨t, decl, prim⟩
        · have u := RowEditAccess.untyped_root_apart (w := k.w) (a := k.x.access.place)
            (tc := d.R.tc) (s := k.x.before) (rt := d.R.rootTy d.st.frames k.x.before)
            (by rw [hplace]; exact rootTy_none d _ untyped) typedT typedB
          exact ⟨fun q hq => (u.1 q hq).1, u.2⟩
        · have addr : RowEdit.addressTy d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before)
              k.x.access.place = some t := by
            rw [hplace]
            simp [RowEdit.addressTy, Place.binding, RowEdit.route, rootTy_own d _ decl]
          exact RowEditAccess.write_primitive prim addr typedT typedB
    exact RowEditAccess.keeps_write wl _ _ _ tests.1 tests.2
  cases hk : k.x.access.kind with
  | read => exact RowEditAccess.keeps_read hk _ _ _
  | write => exact writeLike (Or.inl hk)
  | consume =>
    cases hm : k.x.access.updateTarget with
    | true => exact writeLike (Or.inr ⟨hk, hm⟩)
    | false =>
      have static := ans.2 ⟨kind.symm.trans hk, mark.symm.trans hm⟩
      have t := RowEditAccess.consume_tests k.compare hx hy yt yb (static _ member) mem
      exact RowEditAccess.keeps_consume hk hm _ _ _ t.1 t.2

end Case

end Kernel.RowEditProof
