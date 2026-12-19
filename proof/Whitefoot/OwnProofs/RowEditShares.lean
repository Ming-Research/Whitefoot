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
structure Case (d : RowContext C P Ty) where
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
  compare : CompareAt d.context (d.R.val d.m d.f) d.m.store x.before d.f.act
  select : ∃ (l : Loc Ty) (y : Sel), l ∈ sa.locs ∧
    l.selectsUnder d.R.tc (d.R.val d.m d.f) x.before d.f.act G y ∧ x.access.place ∈ y.places
  shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
    (d.captures pre).input = true
  member : h ∈ (d.captures pre).input.holders
  survives : h ∈ (evStep d.context (d.captures pre).input e).1.holders
  valid : h.invalid = none
  named : h.name ∉ e.boundRefs
  witness : w.Witness d.R.tc (d.R.val d.m d.f) d.f.act G x.before (d.R.rootTy d.st.frames x.before) d.b h

theorem lawful (d : RowContext C P Ty) : LawfulCells d.R.tc := by
  have all := d.reached.1
  unfold RealizesProgram at all
  exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

namespace Case

variable {d : RowContext C P Ty}

theorem ranges (k : Case d) : rangesWellFormed k.x.before = true := by
  obtain ⟨_, _, _, _, _, held, _⟩ := k.facts
  exact (Bool.and_eq_true_iff.mp held).2

theorem resolved (k : Case d) :
    .deref ∉ k.w.loc.known.steps ∧ k.w.loc.suffixResolved :=
  RowEdit.witness_resolved k.boundary.1 k.member k.witness.1.2.2.1

theorem node_at (d : RowContext C P Ty) :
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

/-- The type of a binding of the running activation is the type of its own-mode declaration. -/
theorem rootTy_own (d : RowContext C P Ty) (s : Store) {y : String} {t : Ty}
    (decl : d.b.decl? y = some (t, .own)) :
    d.R.rootTy d.st.frames s (.binding d.f.act y) = some t := by
  obtain ⟨rest, frames⟩ := d.running.2.2.2.2.2
  simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, decl]

/-- A binding that is no own-mode declaration of the activation has no type from its root. -/
theorem rootTy_none (d : RowContext C P Ty) (s : Store) {y : String}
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
The pop clause and the typing of the roots after the access are the other inputs. -/
theorem assemble (walk : RowEditWalk) {d : RowContext C P Ty} (k : Case d)
    (tests : keepsTests d.strand (d.m.originOf d.strand) k.x.access k.w = true)
    (binds : RowEdit.bindingsKept d.f.act k.h.name k.w.loc.root k.x.access)
    (classified : RowEdit.classified d.R.tc k.x.before (d.R.rootTy d.st.frames k.x.before) k.x.access
      (k.w.loc.storageStep d.R.tc (d.R.val d.m d.f) k.x.before d.f.act k.G))
    (roots : k.w.Witness d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.after (d.R.rootTy d.st.frames k.x.before)
      d.b k.h →
      k.w.Witness d.R.tc (d.R.val d.m d.f) d.f.act k.G k.x.after (d.R.rootTy d.st.frames k.x.after) d.b k.h)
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
  exact ⟨by simp only [RowAccess.Keeps, keepsAccess, Bool.and_eq_true]; exact ⟨tests, kept⟩, observed, pop, roots witness⟩

end Kernel.RowEditProof
