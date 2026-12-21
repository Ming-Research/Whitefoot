import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.JoinReduce
import Whitefoot.ConcurrencyProof.JoinInputs
import Whitefoot.ConcurrencyProof.JoinSiblingsApart

/-! # Other protected places and whole records after the replay (#1164)

`memberJoinStorage` proves the shared statement `MemberJoinStorage` of
`ConcurrencyLemmas.lean`. Equal observations at every path under the place
give agreement (`PlaceFrame.observe_agrees`), and each path is one of three
kinds.

* A binding of an activation of a child's subtree. The join drops the
  child's first activation and the child's return keeps no other
  (`JoinReplayed.isolated`, carried to the actual join by the child's
  position); the replay ends every such activation (`JoinReplayed.entry`).
  Neither store has the root.
* A path at or under a target. The targets agree, and each target exists on
  both sides: at the join, by the observations of its strict ancestors, which
  no target covers; after the replay, because each completed child still has
  its first activation (`Segments.firstKept`, `JoinReplayed.present`).
* Any other path. On the replay side the cut keeps its observation across a
  child none of whose writes covers the path (`JoinReplayed.observed`), and
  takes the child's own across one that does (`JoinReplayed.other`). On the
  actual side the last such child's position compares the path, since its
  write, which the child's view covers (`JoinSiblingsApart.coverAt`), leaves
  no sibling's write overlapping the path (`JoinProtection.outsideChild`). With no such child, either one child's
  actual write covers the path and its run alone keeps the launch's
  observation, or no write below the starter covers it; then the two launches
  agree there (`Launch.launchAgrees`).

`MemberChildSources` supplies where the children's isolated accesses lie and
that their events are the child's own, for which `ObligationsSound` gives the
cover.
-/

namespace Kernel

namespace JoinStorage

open Segments

variable {C P Q : Type}

/-- Two members of a pairwise related list are equal or related one way. -/
theorem pairwise_mem {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), l.Pairwise R → ∀ (a b : α), a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => by cases ha
  | x :: xs, h, a, b, ha, hb => by
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact .inl rfl
      · exact .inr (.inl (hx b hb'))
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact .inr (.inr (hx a ha'))
      · exact pairwise_mem xs hxs a b ha' hb'

theorem exists_root (s : Store) (r : Root) : s.placeExists ⟨r, []⟩ = s.rootExists r := by
  simp [Store.placeExists]

theorem exists_binding (s : Store) (act : ActId) (name : String) :
    s.placeExists (Place.binding act name) = s.acts.contains act := by
  rw [show Place.binding act name = ⟨.binding act name, []⟩ from rfl, exists_root]
  rfl

/-- A store has no root at a binding of an activation it lacks. -/
theorem rootGone {s : Store} {x : Place} {act : ActId} {name : String}
    (root : x.root = .binding act name) (gone : act ∉ s.acts) : s.rootExists x.root = false := by
  rw [root]
  show s.acts.contains act = false
  exact Bool.eq_false_iff.mpr fun h => gone (List.contains_iff_mem.mp h)

/-- Under a place that exists on both sides and holds the same value there,
every path shows the same. -/
theorem observe_under {s t : Store} {T x : Place} (cover : T.covers x = true)
    (ex : s.placeExists T = true) (ex' : t.placeExists T = true) (get : s.get? T = t.get? T) :
    s.observe x = t.observe x := by
  obtain ⟨tr, tl⟩ := T
  obtain ⟨xr, xl⟩ := x
  obtain ⟨er, d, hd⟩ := ov_covers_iff.mp cover
  dsimp only at er hd
  subst er hd
  unfold Store.observe
  rw [PlaceFrame.exists_below d tl (ex.trans ex'.symm) (fun e => PlaceFrame.get?_below get e),
    PlaceFrame.get?_below get d]

/-- At an ordinary root, retention is member storage. -/
theorem retained_of {m n : Machine P} {t : Strand P} {p : Place} (ord : OrdinaryRoot p.root)
    (held : ∀ o, p.root = .state o → o ∈ t.reach.holding) : MemberRetained m n t p := by
  have storage : MemberStorage n t p := JoinInputs.storage_of ord held
  unfold MemberRetained
  cases root : p.root with
  | frozen o => rw [root] at ord; exact False.elim ord
  | _ => exact storage

/-- A child's two returns agree at a place whose root is no binding of the
child's subtree. -/
theorem contributed {T : Place → Owned → Prop} {b : MemberSite P} {z : StrandId} {s s' : Store}
    {u v : Machine P} (h : JoinContribution b T z s s' u v) {x : Place}
    (away : ∀ act name, x.root = .binding act name → ¬ z <+: act.1) :
    PlaceAgrees u.store v.store x := by
  apply PlaceFrame.by_root
  · cases r : x.root with
    | binding a nm => simp [Store.rootExists, h.2.2.2.2.1]
    | _ => rfl
  · exact (h.2.2.2.2.2.1 ⟨x.root, []⟩ fun a nm r => away a nm r).symm

/-- A write of a child's isolated return at an ordinary root the starter's
statement holds is no object's cleanup. -/
theorem releaseFree {b : MemberSite P} {ids : List StrandId}
    {z : StrandId} {u : Machine P} (sourced : ChildSources b ids z u) {i : Nat}
    {e : Event} {a : Access} (hi : b.start.trace.size ≤ i) (he : u.trace[i]? = some e)
    (kind : e.kind = .access a) (ord : OrdinaryRoot a.place.root)
    (held : ∀ o, a.place.root = .state o → o ∈ b.starter.reach.holding) :
    u.objectReleaseAt i = false := by
  cases rel : u.objectReleaseAt i with
  | false => rfl
  | true =>
    exfalso
    cases r : a.place.root with
    | state o => exact sourced.kept i e a hi he kind rel o r (held o r)
    | binding _ _ =>
      have free := Ordinary.notCleanup he kind ord (fun o r' => by rw [r] at r'; cases r')
      rw [rel] at free
      cases free
    | constant _ =>
      have free := Ordinary.notCleanup he kind ord (fun o r' => by rw [r] at r'; cases r')
      rw [rel] at free
      cases free
    | frozen o => rw [r] at ord; exact ord
    | word o => rw [r] at ord; exact ord

/-- A write of a child's isolated return after the launch covers the place. -/
def Covers (b : MemberSite P) (u : Machine P) (x : Place) : Prop :=
  ∃ (i : Nat) (e : Event) (a : Access), b.start.trace.size ≤ i ∧ u.trace[i]? = some e ∧
    e.kind = .access a ∧ a.writes = true ∧ a.place.covers x = true

section
variable [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : Place → Owned → Prop} {m n start after next : Machine P} {y : StrandId} {k : MemberKey}
  {st t : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- What every cut of the replay keeps: the machine invariant, no activation
of a replayed child's subtree, a position of each replayed child whose return
keeps no other activation of its subtree than its first, and every target. -/
structure Cut (c : C) (env : Env) (m : Machine P) (b : MemberSite P) (done : List StrandId)
    (q : Machine P) : Prop where
  valid : PlaceFrame.Valid q
  gone : ∀ z ∈ done, ∀ act : ActId, z <+: act.1 → act ∉ q.store.acts
  positions : ∀ z ∈ done, ∃ key child u, MemberPosition c env m z key child b.start u ∧
    ∀ act : ActId, z <+: act.1 → act ∈ u.store.acts → act = (z, 0)
  present : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
    q.store.placeExists (b.starter.reached cl.cell) = true

theorem cuts (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (began : JoinStarted m y st b ids after) {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) : Cut c env m b done q := by
  have reach : ∀ p, st.reached p = b.starter.reached p := fun p => by
    simp only [Strand.reached, ctx.available.reach]
  obtain ⟨_, s0, r0, st0, _⟩ := ctx.paused.birth
  have validStart := (PlaceFrame.step (src := .strand s0) (PlaceFrame.reached r0) st0).valid
  have validAfter := (PlaceFrame.step (src := .strand y)
    (PlaceFrame.alone_valid validStart ctx.paused.alone) ctx.launch).valid
  obtain ⟨siteTargets, contributions⟩ := ctx.facts.sites b ctx.ready.wait.launch
  obtain ⟨reached, _, _, _, _, _, _, occStep, _⟩ := ctx.ready.wait.launch
  have invStart : FrameStep.Inv b.start :=
    FrameStep.inv_reaches (.step _ _ _ (.strand _) occStep (.refl _))
      (FrameStep.inv_reaches reached (FrameStep.inv_start c))
  have samples : ∀ (j : Nat) (cl : Cell), b.cells[j]? = some cl →
      Legal (T cl.cell) cl.family (some (.owned (sample cl.family))) := by
    intro j cl hj
    have mem := List.mem_of_getElem? hj
    have lawful := (ctx.available.targets cl mem).1
    cases hf : cl.family with
    | op identity combine =>
      rw [hf] at lawful
      exact ⟨lawful.1, .inr ⟨_, rfl, lawful.1⟩⟩
    | mark w =>
      have tw := (markTargets siteTargets mem hf).1
      exact ⟨trivial, .inr ⟨_, rfl, tw⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := ctx.launched.stack
  induction pre with
  | launch =>
    refine ⟨validAfter, fun _ h => (nomatch h), fun _ h => (nomatch h), fun i cl hi => ?_⟩
    rw [← reach]
    exact (began.initial i cl hi).2
  | extend done rest z q child key u varied v current frames out _ position input contribution
      replayed _ ih =>
    have hz := input.child
    have starts := JoinProtection.childKey ctx.facts ctx.ready hz position
    have actsEq : v.store.acts = u.store.acts := contribution.2.2.2.2.1
    refine ⟨PlaceFrame.alone_valid ih.valid replayed.path, ?_, ?_, ?_⟩
    · intro z' hz' act below mem
      obtain ⟨inQ, ne⟩ := (replayed.acts act).mp mem
      rcases List.mem_append.mp hz' with old | new
      · exact ih.gone z' old act below inQ
      · rw [List.mem_singleton.mp new] at below
        exact ne (replayed.entry act below inQ)
    · intro z' hz'
      rcases List.mem_append.mp hz' with old | new
      · exact ih.positions z' old
      · rw [List.mem_singleton.mp new]
        exact ⟨key, child, u, position, fun act below mem =>
          replayed.isolated act below (by rw [actsEq]; exact mem)⟩
    · intro i cl hi
      rw [replayed.present i cl hi]
      obtain ⟨tc, hu, _, _⟩ := position.control
      obtain ⟨tc', hv, finished⟩ := input.complete
      have same : tc' = tc := Option.some.inj (hv.symm.trans (contribution.1.trans hu))
      subst same
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
      have hlt : j < b.entries.length := by
        rw [← ctx.launched.size]
        exact (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨_, _, _, _, _, _, inStart, _⟩ :=
        indexed j z b.entries[j].1 b.entries[j].2 hj (List.getElem?_eq_getElem hlt)
      have first := firstKept contributions starts.2.2.2.2.2.2 starts.2.2.2.2.2.1 invStart
        inStart samples position.alone hu finished hi
      rw [← actsEq] at first
      show v.store.placeExists ⟨.binding (z, 0) (copyName i), []⟩ = true
      rw [exists_root]
      show v.store.acts.contains (z, 0) = true
      exact List.contains_iff_mem.mpr first

/-- The join keeps whether each target exists: the target's strict ancestors
are under no target, and its root is no child's first activation. -/
theorem joinExists (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {cl : Cell} (hc : cl ∈ b.cells) {X : Place} (hX : b.starter.reached cl.cell = X) :
    m.store.placeExists X = next.store.placeExists X := by
  have reach : ∀ p, st.reached p = b.starter.reached p := fun p => by
    simp only [Strand.reached, ctx.available.reach]
  obtain ⟨_, _, _, away, _⟩ := ctx.available.targets cl hc
  have apart := ctx.available.apart
  obtain ⟨r, l⟩ := X
  simp only [reach, hX] at away
  rcases rel_nil_or_snoc l with rfl | ⟨l', j, rfl⟩
  · rw [exists_root, exists_root]
    cases r with
    | binding a nm =>
      simp only [Store.rootExists]
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      rw [ctx.reduced.acts a]
      refine ⟨fun h => ⟨h, fun mem => ?_⟩, fun h => h.1⟩
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp mem
      exact away z hz nm (by rw [← eq])
    | _ => rfl
  · apply PlaceFrame.exists_snoc_of_observe j
    refine JoinReduce.observes ctx.available ctx.step ⟨r, l'⟩ (fun z hz name e => away z hz name e) ?_
    intro cl' hc'
    cases h : (st.reached cl'.cell).covers ⟨r, l'⟩ with
    | false => rfl
    | true =>
      exfalso
      rw [reach] at h
      have big : (b.starter.reached cl'.cell).covers ⟨r, l' ++ [j]⟩ = true :=
        ov_covers_trans h (ov_covers_iff.mpr ⟨rfl, ⟨[j], rfl⟩⟩)
      rcases pairwise_mem _ apart cl' cl hc' hc with same | sep | sep
      · subst same
        rw [hX] at h
        have len := (ov_covers_iff.mp h).2.length_le
        simp only [List.length_append, List.length_singleton] at len
        omega
      · simp only [reach, hX] at sep
        simp [Place.overlaps, big] at sep
      · simp only [reach, hX] at sep
        simp [Place.overlaps, big] at sep

/-- On the replay side, a path under no target, outside every child's
subtree, keeps the launch's observation until a child writes at or above
it; after the last such child it shows what that child's return shows. -/
theorem iso (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (sources : MemberChildSources) {x : Place} (hord : OrdinaryRoot x.root)
    (held : ∀ o, x.root = .state o → o ∈ b.starter.reach.holding)
    (notChild : ∀ z ∈ ids, ∀ act name, x.root = .binding act name → ¬ z <+: act.1)
    (notTarget : ∀ cl ∈ b.cells, (b.starter.reached cl.cell).covers x = false)
    {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) :
    ((∀ z ∈ done, ∃ key child u, MemberPosition c env m z key child b.start u ∧
        ¬ Covers b u x) ∧ q.store.observe x = after.store.observe x) ∨
    ∃ z ∈ done, z ∈ ids ∧ ∃ key child u, MemberPosition c env m z key child b.start u ∧
      Covers b u x ∧ q.store.observe x = u.store.observe x := by
  have src := sources C P Q c env J V den T m y k st b ids n start after next t ctx
  induction pre with
  | launch => exact .inl ⟨fun _ h => (nomatch h), rfl⟩
  | extend done rest z q child key u varied v current frames out _ position input contribution
      replayed _ ih =>
    have hz := input.child
    have notOwn : ∀ name, x.root ≠ .binding (z, 0) name :=
      fun name r => notChild z hz (z, 0) name r (Lineage.self z)
    by_cases cov : Covers b u x
    · right
      refine ⟨z, List.mem_append_right _ (List.mem_singleton_self z), hz, key, child, u,
        position, cov, ?_⟩
      obtain ⟨i, e, a, hi, he, kind, aw, ac⟩ := cov
      have sourced := src z hz child key u position
      have aroot : a.place.root = x.root := (ov_covers_iff.mp ac).1.symm
      have rel := releaseFree sourced hi he kind (by rw [aroot]; exact hord)
        (fun o r => held o (aroot.symm.trans r))
      have access : ChildAccess b u a := ⟨i, e, hi, he, kind, rel⟩
      obtain ⟨steps, stack⟩ := replayed.stack
      have storage : MemberStorage out { current with frames := frames, steps := steps } x :=
        JoinInputs.storage_of hord fun o r => by
          show o ∈ current.reach.holding
          rw [input.running.2.2.2.2]
          exact held o r
      have clear : ∀ cl ∈ b.cells, x.overlaps (b.starter.reached cl.cell) = false := by
        intro cl hc
        unfold Place.overlaps
        rw [notTarget cl hc, Bool.or_false]
        cases h : x.covers (b.starter.reached cl.cell) with
        | false => rfl
        | true =>
          have bad := sourced.targets a access cl hc
          simp [Place.overlaps, ov_covers_trans ac h] at bad
      have release := objectReleaseAt_congr contribution.2.1 contribution.2.2.2.1 i
      have he' : v.trace[i]? = some e := by
        rw [contribution.2.1]
        exact he
      have rel' : v.objectReleaseAt i = false := by
        rw [release]
        exact rel
      have agree := (replayed.other _ stack x storage notOwn clear).2 i e a hi he' kind rel' aw ac
      exact (PlaceFrame.agrees_observe agree).symm.trans
        (PlaceFrame.agrees_observe (contributed contribution (notChild z hz))).symm
    · have compared : ReplayCompared z current.reach.holding (fun _ => True) x.root := by
        cases r : x.root with
        | state o =>
          show z <+: o.1 ∨ o ∈ current.reach.holding
          exact Or.inr (by rw [input.running.2.2.2.2]; exact held o r)
        | binding _ _ => exact True.intro
        | constant _ => exact True.intro
        | frozen o => rw [r] at hord; exact False.elim hord
        | word o => rw [r] at hord; exact False.elim hord
      have clean : ∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
          e.kind = .access a → a.writes = true → a.place.covers x = false := by
        intro i e a hi he kind aw
        cases h : a.place.covers x with
        | false => rfl
        | true =>
          have he' : u.trace[i]? = some e := by
            rw [← contribution.2.1]
            exact he
          exact (cov ⟨i, e, a, hi, he', kind, aw, h⟩).elim
      have kept : ∀ act name, x.root = .binding act name →
          (act ∈ b.start.store.acts ↔ act ∈ v.store.acts) := by
        intro act name r
        rw [contribution.2.2.2.2.1]
        exact JoinProtection.soloActsAlong ctx.facts ctx.ready hz position act
          (notChild z hz act name r)
      have observed := replayed.observed x hord notOwn notTarget compared clean kept
      rcases ih with ⟨all, eq⟩ | ⟨z', mem, hz', key', child', u', pos', cov', eq⟩
      · refine .inl ⟨fun z'' h => ?_, observed.symm.trans eq⟩
        rcases List.mem_append.mp h with old | new
        · exact all z'' old
        · rw [List.mem_singleton.mp new]
          exact ⟨key, child, u, position, cov⟩
      · exact .inr ⟨z', List.mem_append_left _ mem, hz', key', child', u', pos', cov',
          observed.symm.trans eq⟩

end

end JoinStorage

/-- #1164. -/
theorem memberJoinStorage : MemberJoinStorage := by
  intro begun _ sources C P Q _ c env J V den T m y k st b ids n start after next t ctx
    u pre s _ control targets p ord kept outside
  have src := sources C P Q c env J V den T m y k st b ids n start after next t ctx
  have began := begun C P Q c env J V den T m y k st b ids n start after next t ctx
  have reach : ∀ q, st.reached q = b.starter.reached q := fun q => by
    simp only [Strand.reached, ctx.available.reach]
  have cut := JoinStorage.cuts ctx began pre
  have validNext : PlaceFrame.Valid next :=
    (PlaceFrame.step (src := .strand y) (PlaceFrame.reached ctx.facts.reached) ctx.step).valid
  have sReach : s.reach = b.starter.reach := by
    have h1 : t.reach = s.reach := control.2.2.1
    have h2 : t.reach = st.reach := by
      rw [ctx.reduced.resumed]
      unfold Strand.goto
      split <;> rfl
    rw [← h1, h2, ctx.available.reach]
  have heldP : ∀ o, p.root = .state o → o ∈ b.starter.reach.holding := by
    intro o r
    have h := kept
    simp only [MemberRetained, MemberStorage, r] at h
    rw [← sReach]
    exact h
  apply PlaceFrame.observe_agrees
  intro x hx
  have root : x.root = p.root := (ov_covers_iff.mp hx).1
  have hord : OrdinaryRoot x.root := root ▸ ord
  have held : ∀ o, x.root = .state o → o ∈ b.starter.reach.holding :=
    fun o r => heldP o (root ▸ r)
  by_cases hA : ∃ z ∈ ids, ∃ act name, p.root = .binding act name ∧ z <+: act.1
  · -- A binding of a child's subtree: neither side keeps its activation.
    obtain ⟨z, hz, act, name, rootP, below⟩ := hA
    have goneU : act ∉ u.store.acts := cut.gone z hz act below
    have goneNext : act ∉ next.store.acts := by
      intro mem
      obtain ⟨inM, notFirst⟩ := (ctx.reduced.acts act).mp mem
      obtain ⟨key, child, uz, position, only⟩ := cut.positions z hz
      obtain ⟨_, _, _, agree⟩ := position.control
      have same := agree (Place.binding act name)
        (JoinStorage.retained_of trivial (fun o r => by simp [Place.binding] at r))
        (JoinProtection.subtreeKept ctx.facts ctx.ready z hz _ act name rfl below)
      have e := same.1
      rw [JoinStorage.exists_binding, JoinStorage.exists_binding] at e
      have hc : uz.store.acts.contains act = true := e.symm.trans (List.contains_iff_mem.mpr inM)
      exact notFirst (List.mem_map.mpr
        ⟨z, hz, (only act below (List.contains_iff_mem.mp hc)).symm⟩)
    have rootX : x.root = .binding act name := root.trans rootP
    rw [PlaceFrame.observe_absent (p := x) validNext.2.1 (JoinStorage.rootGone rootX goneNext),
      PlaceFrame.observe_absent (p := x) cut.valid.2.1 (JoinStorage.rootGone rootX goneU)]
  have notChild : ∀ z ∈ ids, ∀ act name, x.root = .binding act name → ¬ z <+: act.1 :=
    fun z hz act name r below => hA ⟨z, hz, act, name, root.symm.trans r, below⟩
  have notChildBinding : ∀ z ∈ ids, ∀ name, x.root ≠ .binding (z, 0) name :=
    fun z hz name r => notChild z hz (z, 0) name r (Lineage.self z)
  by_cases hT : ∃ cl ∈ b.cells, (b.starter.reached cl.cell).covers x = true
  · -- At or under a target: the targets agree and exist on both sides.
    obtain ⟨cl, hc, cover⟩ := hT
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    have getT := targets i cl hi
    rw [reach] at getT
    have mT : m.store.placeExists (b.starter.reached cl.cell) = true := by
      obtain ⟨_, _, _, _, defined⟩ := ctx.available.targets cl hc
      have valid := defined _ (JoinProtection.writeAt _ _)
      have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
      rw [← reach]
      exact live
    exact JoinStorage.observe_under cover ((JoinStorage.joinExists ctx hc rfl).symm.trans mT)
      (cut.present i cl hi) getT
  have notTarget : ∀ cl ∈ b.cells, (b.starter.reached cl.cell).covers x = false :=
    fun cl hc => Bool.eq_false_iff.mpr fun h => hT ⟨cl, hc, h⟩
  have outsideX : OutsidePreserves c env start next y x :=
    fun u' v' src' path step' rest notY =>
      PlaceFrame.agrees_below (outside u' v' src' path step' rest notY) hx
  obtain ⟨_, _, _, _, toBefore, _⟩ := ctx.paused.birth
  have launchStep := ctx.ready.wait.launch.2.2.2.2.2.2.2.1
  have launchRest := ctx.ready.wait.launch.2.2.2.2.2.2.2.2
  have toNext : Reaches c env m next := .step _ _ _ (.strand y) ctx.step (.refl _)
  have toStart : Reaches c env start b.start :=
    Lineage.append toBefore (.step _ _ _ (.strand b.starter.id) launchStep (.refl _))
  have outY : OutsidePreserves c env b.start m y x := fun u' v' src' path step' rest notY =>
    outsideX u' v' src' (Lineage.append toStart path) step' (Lineage.append rest toNext) notY
  have joinKeeps : m.store.observe x = next.store.observe x :=
    JoinReduce.observes ctx.available ctx.step x notChildBinding
      (fun cl hc => by rw [reach]; exact notTarget cl hc)
  have holdsAt : ∀ {z : StrandId} {key : MemberKey} {child tz : Strand P} {uz : Machine P},
      z ∈ ids → MemberPosition c env m z key child b.start uz → uz.strand? z = some tz →
        MemberRetained m uz tz x := fun hz position hu =>
    JoinStorage.retained_of hord (fun o r => by
      rw [JoinProtection.childHolding ctx.facts ctx.ready hz position hu]
      exact held o r)
  rcases JoinStorage.iso ctx sources hord held notChild notTarget pre with
    ⟨all, isoEq⟩ | ⟨z, _, hz, key, child, uz, position, cov, isoEq⟩
  · -- No replayed child writes at or above `x`.
    have atLaunch : b.start.store.observe x = m.store.observe x := by
      by_cases w : ∃ u' v' src', Reaches c env b.start u' ∧ stepAt c env u' src' = some v' ∧
          Reaches c env v' m ∧ y <+: u'.originOf src'.concerns ∧ ∃ e ∈ stepEvents u' v', ∃ d,
            e.kind = .access d ∧ d.writes = true ∧ d.place.covers x = true
      · obtain ⟨u', v', src', path, step', rest, inside, e, he, d, kind, dw, dc⟩ := w
        have droot : d.place.root = x.root := (ov_covers_iff.mp dc).1.symm
        obtain ⟨z, hz, _, starts, _, dcov, _⟩ := JoinProtection.actualWrite ctx.facts ctx.ready
          path step' rest inside he kind dw (droot ▸ hord) (fun o r => held o (droot ▸ r))
        have outZ := JoinProtection.outsideChild ctx.facts ctx.ready starts
          (JoinProtection.membersAtJoin ctx.ready) dcov dw dc hord held notChild outY
        obtain ⟨_, _, uz, position, nocov⟩ := all z hz
        obtain ⟨tz, hu, _, agree⟩ := position.control
        have atM := agree x (holdsAt hz position hu) outZ
        have solo := JoinProtection.soloObserve ctx.facts ctx.ready hz position (notChild z hz)
          (fun ev hev acc kind' aw' => Bool.eq_false_iff.mpr fun h => by
            obtain ⟨i, hi, he'⟩ := JoinSiblingsApart.mem_stepEvents hev
            exact nocov ⟨i, ev, acc, hi, he', kind', aw', h⟩)
        exact solo.trans (PlaceFrame.agrees_observe atM).symm
      · exact JoinProtection.keptSinceLaunch ctx.facts ctx.ready notChild outY
          (fun u' v' src' path step' rest inside e he d kind dw => Bool.eq_false_iff.mpr fun h =>
            w ⟨u', v', src', path, step', rest, inside, e, he, d, kind, dw, h⟩)
    have places := memberPlacesStable_of memberPlaceFrame memberLineage memberPlaceSources
      memberOrdinaryPlaces memberObjectPlaces
    obtain ⟨after', move, agreeLaunch⟩ :=
      Launch.launchAgrees memberFactsRestrict places ctx.facts ctx.ready.wait ctx.paused
    have eqAfter : after' = after := Option.some.inj (move.symm.trans ctx.launch)
    subst after'
    obtain ⟨_, _, pctl, pagree⟩ := ctx.paused.control
    have toNextFromBefore : Reaches c env b.before next :=
      .step _ _ _ (.strand b.starter.id) launchStep (Lineage.append launchRest toNext)
    have prior := pagree x (JoinStorage.retained_of hord (fun o r => by
        rw [← pctl.2.2.1]
        exact held o r))
      (fun u' v' src' path step' rest notY =>
        outsideX u' v' src' path step' (Lineage.append rest toNextFromBefore) notY)
    calc next.store.observe x = m.store.observe x := joinKeeps.symm
      _ = b.start.store.observe x := atLaunch.symm
      _ = b.store.observe x :=
        PlaceFrame.agrees_observe (JoinProtection.launchBound ctx.ready.wait x notChildBinding)
      _ = after.store.observe x := PlaceFrame.agrees_observe (agreeLaunch x notChildBinding prior)
      _ = u.store.observe x := isoEq.symm
  · -- The last replayed child writing at or above `x` decides it on both sides.
    obtain ⟨i, e, a, hi, he, kind, aw, ac⟩ := cov
    have sourced := src z hz child key uz position
    have aroot : a.place.root = x.root := (ov_covers_iff.mp ac).1.symm
    have rel := JoinStorage.releaseFree sourced hi he kind (by rw [aroot]; exact hord)
      (fun o r => held o (aroot.symm.trans r))
    have starts := JoinProtection.childKey ctx.facts ctx.ready hz position
    have covered := JoinSiblingsApart.coverAt ctx.facts ctx.ready.wait.launch starts position.birth
      position.alone sourced.members he (sourced.origin i e hi he) kind rel
    have outZ := JoinProtection.outsideChild ctx.facts ctx.ready starts sourced.members covered aw
      ac hord held notChild outY
    obtain ⟨tz, hu, _, agree⟩ := position.control
    have atM := agree x (holdsAt hz position hu) outZ
    calc next.store.observe x = m.store.observe x := joinKeeps.symm
      _ = uz.store.observe x := PlaceFrame.agrees_observe atM
      _ = u.store.observe x := isoEq.symm

end Kernel
