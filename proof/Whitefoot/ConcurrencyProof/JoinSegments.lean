module

public import Whitefoot.ConcurrencyProof.JoinStart
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.JoinCopies

/-! # Replay in entry order and the accumulated values (#1163)

`memberJoinSegments` proves `MemberJoinSegments` of `ConcurrencyLemmas.lean`.
From the isolated launch it replays the children one at a time in entry
order with `MemberJoinReplay`. Each child starts from the actual launch store
with its copies set to the values its targets hold at the cut
(`JoinCopies.lean`), a legal start of `MemberSite.Contributions`. The cut's inputs compare the cut with the
actual launch at the accesses of the child's isolated return; they move to
the varied start once, since the two starts differ only at the child's
copies. The child's contribution relates its two returns, the replay puts
the varied return's copies at the targets, and each link of `JoinPrefix`
follows by rewriting.

A target exists at the next cut where the child's copy exists at its varied
return. That copy exists because the child's first activation is still there
at its return: started from a value at every copy, the child leaves a value
at each (`Family.Leaves`), and a binding that holds a value belongs to an
activation that exists (`FrameStep.Inv`). The returns from the two starts
have the same activations.
-/

@[expose] public section


namespace Kernel

namespace Segments

variable {C P Q : Type}

theorem copyStarts (i : Nat) : (copyName i).startsWith copyPrefix = true := by
  rw [copyName, String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

/-- A program name is no copy's. -/
theorem notCopy {a a' : ActId} {name : String} (plain : name.startsWith copyPrefix = false)
    (j : Nat) : (Place.binding a name).root ≠ (copyPlace a' j).root := by
  intro e
  obtain ⟨_, hn⟩ := Root.binding.inj e
  have h := copyStarts j
  rw [← hn, plain] at h
  cases h

/-! ## The children and the starter's record -/

theorem dropAt {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    l.drop k = x :: l.drop (k + 1) := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons lt, e]

theorem atLength {α : Type} (l : List α) (x : α) (r : List α) : (l ++ x :: r)[l.length]? = some x := by
  induction l with
  | nil => simp
  | cons a l ih => simp

theorem if_prefix {α : Type} {z o : StrandId} {x y : α} (h : z <+: o) :
    (if z.isPrefixOf o then x else y) = x := by
  simp [List.isPrefixOf_iff_prefix.mpr h]

theorem if_apart {α : Type} {z o : StrandId} {x y : α} (h : ¬ z <+: o) :
    (if z.isPrefixOf o then x else y) = y := by
  have e : ¬ z.isPrefixOf o = true := fun e => h (List.isPrefixOf_iff_prefix.mp e)
  simp [e]

section
variable {b : MemberSite P} {ids : List StrandId} {n after : Machine P}

/-- Each child extends the launching frame's origin by one index. -/
theorem idLength (h : JoinLaunch b ids n after) {z : StrandId} (hz : z ∈ ids) :
    z.length = b.frame.origin.length + 1 := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [h.size] at lt
  obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[j]? = some (entry, args) :=
    ⟨b.entries[j].1, b.entries[j].2, List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, indexed⟩ := h.stack
  rw [(indexed j z entry args hj ha).1]
  simp

/-- Two children under one origin are the same child. -/
theorem sibling (h : JoinLaunch b ids n after) {z w o : StrandId} (hz : z ∈ ids) (hw : w ∈ ids)
    (zo : z <+: o) (wo : w <+: o) : z = w := by
  have e : z.length = w.length := by rw [idLength h hz, idLength h hw]
  exact Lineage.equal (Lineage.shorter zo wo (Nat.le_of_eq e)) (Nat.le_of_eq e.symm)

end

theorem objectReleaseAt_congr {u v : Machine P} (trace : v.trace = u.trace)
    (objects : v.objects = u.objects) (i : Nat) : v.objectReleaseAt i = u.objectReleaseAt i := by
  cases u
  cases v
  dsimp only at trace objects
  subst trace
  subst objects
  rfl

theorem memberControl_of {m n : Machine P} {t s : Strand P} (frames : t.frames = s.frames)
    (completed : t.completed = false) (sCompleted : s.completed = false) (reach : t.reach = s.reach)
    (pending : t.pending = []) (sPending : s.pending = []) (mode : t.mode = .run)
    (sMode : s.mode = .run) (id : t.id = s.id) (member : t.member = true)
    (sMember : s.member = true) (result : t.resultTo = none) (sResult : s.resultTo = none) :
    MemberControl m n t s :=
  ⟨frames, completed.trans sCompleted.symm, reach, by simp [pending, sPending],
    by simp [sPending], mode, sMode, id, member, sMember, result, sResult⟩

section
variable [Code C P] {c : C} {env : Env}

theorem weaken {s : StrandId} {inside inside' : Machine P → Prop} {a b : Machine P}
    (h : ∀ x, inside x → inside' x) (path : StepsAlone c env s inside a b) :
    StepsAlone c env s inside' a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ here move _ ih => exact .step _ _ _ (h _ here) move ih

end

/-- A cut of the replay in entry order: `done` replayed and `rest` to come,
at `q`. The starter runs the frames of `rest` above the continuation, the
counts are the actual ones under each replayed child and the launch's
elsewhere, and each target exists and holds a legal start for the next
child's copy. -/
structure ReplayCut [Code C P] (c : C) (env : Env) (T : CellDomain) (m : Machine P)
    (st : Strand P) (b : MemberSite P) (ids : List StrandId) (after : Machine P) (t₀ : Strand P)
    (frames resume : List (Frame P)) (done rest : List StrandId) (q : Machine P) : Prop where
  chain : JoinPrefix c env T m st b ids after done rest q
  parts : ids = done ++ rest
  path : StepsAlone c env.solo b.starter.id
    (fun a => ∀ z ∈ rest, ¬ z <+: a.originOf b.starter.id) after q
  stack : ∃ steps, q.strand? b.starter.id =
    some { t₀ with frames := frames.drop done.length ++ resume, steps }
  inside : ∀ o, (∃ z ∈ done, z <+: o) → q.counts o = m.counts o
  outside : ∀ o, (∀ z ∈ done, ¬ z <+: o) → q.counts o = after.counts o
  present : ∀ x : CellPart, b.Uses c env x →
    q.store.placeExists (b.starter.reached x.cell) = true
  legal : ∀ x : CellPart, b.Uses c env x →
    Legal (T x) x.family (q.store.get? (b.starter.reached x.cell))

end Segments

open Segments in
theorem memberJoinSegments : MemberJoinSegments := by
  intro replay begun _ C P Q _ c env J V den T m y k st b ids n start after next t ctx inputs
  have started := begun C P Q c env J V den T m y k st b ids n start after next t ctx
  have places := memberPlacesStable_of memberPlaceFrame memberLineage memberPlaceSources
    memberOrdinaryPlaces memberObjectPlaces
  obtain ⟨t₀, frames, callers, starterFrames, ht₀, t₀frames, t₀reach, t₀mode, t₀pending, t₀done,
    framesLen, indexed⟩ := ctx.launched.stack
  obtain ⟨resume, hresume⟩ : ∃ r : List (Frame P), r = { b.frame with point := b.next } :: callers :=
    ⟨_, rfl⟩
  rw [← hresume] at t₀frames
  obtain ⟨siteTargets, contributions⟩ := ctx.facts.sites b ctx.ready.wait.launch
  have reach : ∀ p, st.reached p = b.starter.reached p := fun p => by
    simp only [Strand.reached, ctx.available.reach]
  -- The cut at the launch.
  have base : ReplayCut c env T m st b ids after t₀ frames resume [] ids after := {
    chain := .launch
    parts := (List.nil_append ids).symm
    path := .refl _
    stack := ⟨t₀.steps, by rw [List.length_nil, List.drop_zero, ← t₀frames]; exact ht₀⟩
    inside := fun _ ⟨_, hz, _⟩ => by simp at hz
    outside := fun _ _ => rfl
    present := fun x hx => by
      have h := (started.initial x hx).2
      rwa [reach] at h
    legal := fun x hx => by
      obtain ⟨_, holds, same, _, _⟩ := ctx.available.targets x hx
      have init := (started.initial x hx).1
      rw [reach] at init holds same
      rw [← init]
      refine legal_of_holds holds fun w hf => ?_
      rw [same.2 _ (ov_covers_refl _)]
      exact (markTargets siteTargets hx hf).2 }
  -- One more child.
  have extend : ∀ (done : List StrandId) (z : StrandId) (rest : List StrandId) (q : Machine P),
      ReplayCut c env T m st b ids after t₀ frames resume done (z :: rest) q →
      ∃ out, ReplayCut c env T m st b ids after t₀ frames resume (done ++ [z]) rest out := by
    intro done z rest q cut
    obtain ⟨steps, hq⟩ := cut.stack
    have nd : List.Pairwise (· ≠ ·) (done ++ z :: rest) := by
      rw [← cut.parts]
      exact ctx.launched.distinct
    obtain ⟨_, ndRest, cross⟩ := List.pairwise_append.mp nd
    have notDone : z ∉ done := fun hd => cross z hd z (by simp) rfl
    have notRest : z ∉ rest := fun hr => (List.pairwise_cons.mp ndRest).1 z hr rfl
    have inIds : ∀ x, x ∈ done ∨ x ∈ z :: rest → x ∈ ids := fun x hx => by
      rw [cut.parts]
      exact List.mem_append.mpr hx
    have hz : z ∈ ids := inIds z (.inr (by simp))
    -- The child's actual position and its contribution.
    obtain ⟨child, key, u, childDone, _, fresh, pos, copies⟩ := ctx.available.children z hz
    obtain ⟨tc, hu, uctl, _⟩ := pos.control
    have tcDone : tc.completed = true := uctl.2.1.symm.trans childDone
    obtain ⟨_, _, _, _, _, _, born, _⟩ := pos.birth
    obtain ⟨initCopies, actual, run⟩ := contributions z key born fresh
    have starts : b.Starts z key := JoinProtection.startsOf ctx.ready.wait.launch born fresh
    obtain ⟨⟨actIn, argsIn, ordAccess⟩, objectIn⟩ := inputs done z rest q cut.chain child key u pos
    -- Its entry and its frame on the starter's stack.
    have hk : ids[done.length]? = some z := by
      rw [cut.parts]
      exact atLength done z rest
    have klt : done.length < b.entries.length := by
      rw [← ctx.launched.size]
      exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨entry, args, ha⟩ : ∃ entry args, b.entries[done.length]? = some (entry, args) :=
      ⟨b.entries[done.length].1, b.entries[done.length].2,
        List.getElem?_eq_some_iff.mpr ⟨klt, rfl⟩⟩
    obtain ⟨_, hframe, _, _, _, _, _, _, ⟨ch, hch, _, chFrames, _⟩, _⟩ :=
      indexed done.length z entry args hk ha
    -- The varied start: each copy holds what its target holds at the cut.
    obtain ⟨init, legalStart, copiesStart⟩ :=
      varied_start ctx.facts ctx.ready ctx.launched starts cut.legal
    obtain ⟨varied, hvaried⟩ :
        ∃ s : Store, s = copyStore b.start.store z init b.cells.length := ⟨_, rfl⟩
    have variedCopy : ∀ x : CellPart, b.Uses c env x →
        varied.get? (x.copy (z, 0)) = q.store.get? (b.starter.reached x.cell) := by
      rw [hvaried]
      exact copiesStart
    have variedAgrees : ∀ p : Place,
        (∀ j, j < b.cells.length → p.root ≠ (copyPlace (z, 0) j).root) →
        PlaceAgrees b.start.store varied p := by
      intro p away
      rw [hvaried]
      exact PlaceFrame.by_root (copyStore_rootExists _).symm (copyStore_root_other away).symm
    have variedLegal : b.CopyStarts T z varied := by
      rw [hvaried]
      exact legalStart
    obtain ⟨_, v, vpath, strand', trace', origins', ⟨objects', _⟩, acts', other', _, leaves⟩ :=
      run _ _ actual variedLegal u pos.alone
    have contribution : JoinContribution b T z b.start.store varied u v :=
      ⟨strand', trace', origins', objects', acts', other', fun x hx => leaves tc hu tcDone x hx⟩
    have leavesAt : ∀ x : CellPart, x.In b.cells →
        x.family.Leaves (T x) (b.start.store.get? (x.copy (z, 0)))
          (varied.get? (x.copy (z, 0))) (u.store.get? (x.copy (z, 0)))
          (v.store.get? (x.copy (z, 0))) :=
      fun x hx => leaves tc hu tcDone x hx
    have release : ∀ i, v.objectReleaseAt i = u.objectReleaseAt i :=
      objectReleaseAt_congr trace' objects'
    have vcounts : ∀ o, v.counts o = u.counts o := fun o => by
      simp only [Machine.counts, origins']
    -- The replay of this child from the cut.
    have input : JoinReplayInput c env T b ids after z varied v q
        { t₀ with frames := frames.drop done.length ++ resume, steps }
        (frames.drop (done.length + 1) ++ resume) := {
      child := hz
      legal := variedLegal
      isolated := vpath
      complete := ⟨tc, strand'.trans hu, tcDone⟩
      earlier := weaken (fun _ h => h z (by simp)) cut.path
      running := ⟨hq, t₀mode, t₀pending, t₀done, t₀reach⟩
      frame := ⟨by rw [hresume]; simp, ch, _, hch, chFrames, by
        show frames.drop done.length ++ resume = _ :: (frames.drop (done.length + 1) ++ resume)
        rw [dropAt hframe, List.cons_append]⟩
      counts := fun o zo => (cut.outside o fun x hx xo =>
          notDone (sibling ctx.launched (inIds x (.inl hx)) hz xo zo ▸ hx)).trans
        (started.fresh z hz o zo)
      arguments := ⟨actIn, fun name plain => (argsIn name plain).trans
        ((variedAgrees (Place.binding (z, 0) name) fun j _ => notCopy plain j).2 _
          (ov_covers_refl _))⟩
      copies := fun x hx => ⟨cut.present x hx, (variedCopy x hx).symm⟩
      places := fun i e a le he kind hrel away lives => by
        rw [trace'] at he
        rw [release] at hrel
        refine PlaceFrame.chain ?_ (variedAgrees a.place away)
        rcases Classical.em (OrdinaryRoot a.place.root) with ord | ord
        · exact ordAccess i e a le he kind hrel ord away
        · exact objectIn i e a le he kind hrel ord lives }
    obtain ⟨out, replayed⟩ := replay C P Q c env J V den T m ctx.facts y k st b ids n start after
      ctx.ready ctx.paused ctx.launch ctx.launched z varied v q _ _ input
    -- Each target's link across the child's frames.
    have links : ∀ x : CellPart, b.Uses c env x →
        let p := st.reached x.cell
        x.family.Leaves (T x) x.family.initialCopy (q.store.get? p)
          (m.store.get? (x.copy (z, 0))) (out.store.get? p) := by
      intro x hx
      have h := leavesAt x hx.1
      have mu : m.store.get? (x.copy (z, 0)) = u.store.get? (x.copy (z, 0)) := (copies x hx.1).1
      rw [initCopies x hx.1, variedCopy x hx, ← mu, ← replayed.targets x hx] at h
      show x.family.Leaves (T x) x.family.initialCopy (q.store.get? (st.reached x.cell))
        (m.store.get? (x.copy (z, 0))) (out.store.get? (st.reached x.cell))
      rw [reach]
      exact h
    have kept : ∀ x : CellPart, b.Uses c env x → (z, 0) ∈ v.store.acts :=
      fun x hx => by
        rw [acts']
        exact firstKept ctx.facts ctx.ready ctx.launched starts actual pos.alone hu tcDone hx
    have before : StepsAlone c env.solo b.starter.id
        (fun a => ∀ x ∈ rest, ¬ x <+: a.originOf b.starter.id) after q :=
      weaken (fun _ h x hx => h x (List.mem_cons_of_mem _ hx)) cut.path
    have during : StepsAlone c env.solo b.starter.id
        (fun a => ∀ x ∈ rest, ¬ x <+: a.originOf b.starter.id) q out :=
      weaken (fun _ zo x hx xo => notRest (sibling ctx.launched hz
        (inIds x (.inr (List.mem_cons_of_mem _ hx))) zo xo ▸ hx)) replayed.path
    refine ⟨out, {
      chain := .extend done rest z q child key u varied v _ _ out cut.chain pos input contribution
        replayed links
      parts := by rw [cut.parts]; simp
      path := before.trans during
      stack := by
        obtain ⟨s', hs'⟩ := replayed.stack
        refine ⟨s', ?_⟩
        rw [List.length_append, List.length_singleton]
        exact hs'
      inside := fun o ⟨x, hx, xo⟩ => by
        rw [replayed.counts o]
        rcases List.mem_append.mp hx with old | new
        · have apart : ¬ z <+: o := fun zo =>
            notDone (sibling ctx.launched hz (inIds x (.inl old)) zo xo ▸ old)
          rw [if_apart apart]
          exact cut.inside o ⟨x, old, xo⟩
        · have e : x = z := List.mem_singleton.mp new
          rw [e] at xo
          rw [if_prefix xo, vcounts]
          exact (pos.counts o xo).symm
      outside := fun o away => by
        rw [replayed.counts o, if_apart (away z (by simp))]
        exact cut.outside o fun x hx => away x (List.mem_append_left _ hx)
      present := fun x hx => by
        rw [replayed.present x hx]
        exact partExists ctx.ready.wait.launch contributions starts (startAct ctx.launched starts)
          variedLegal vpath hx.1 (kept x hx)
      legal := fun x hx => by
        rw [replayed.targets x hx]
        refine leaves_legal (ctx.available.targets x hx).1
          (fun w hf => (markTargets siteTargets hx hf).1) ?_ (leavesAt x hx.1)
        rw [variedCopy x hx]
        exact cut.legal x hx }⟩
  -- Every child in entry order.
  have finish : ∀ (rest done : List StrandId) (q : Machine P),
      ReplayCut c env T m st b ids after t₀ frames resume done rest q →
      ∃ u, ReplayCut c env T m st b ids after t₀ frames resume ids [] u := by
    intro rest
    induction rest with
    | nil =>
      intro done q cut
      have e : done = ids := by rw [cut.parts, List.append_nil]
      rw [e] at cut
      exact ⟨q, cut⟩
    | cons z rest ih =>
      intro done q cut
      obtain ⟨out, next⟩ := extend done z rest q cut
      exact ih _ _ next
  obtain ⟨u, cut⟩ := finish ids [] after base
  obtain ⟨s', hs⟩ := cut.stack
  have dropAll : frames.drop ids.length = [] := by
    rw [← framesLen]
    simp
  -- The starter's record at the launch and at the reduction.
  obtain ⟨tt, htt, ⟨_, _, _, _, _, _, _, _, sMember, tMember, sResult, tResult⟩, _⟩ :=
    ctx.paused.control
  obtain ⟨after', t', x, step', ht', hx, xMember, xResult⟩ :=
    Launch.launchRecord memberFactsRestrict places ctx.facts ctx.ready.wait ctx.paused
  have e1 : after' = after := Option.some.inj (step'.symm.trans ctx.launch)
  rw [e1] at ht'
  have e2 : t' = t₀ := Option.some.inj (ht'.symm.trans ht₀)
  have e3 : x = tt := Option.some.inj (hx.symm.trans htt)
  rw [e2, e3] at xMember xResult
  obtain ⟨stMember, stResult⟩ := JoinProtection.waitingRecord ctx.ready.wait
  have stFrames : st.frames = b.frame :: callers := started.frames.trans starterFrames
  have resumed : t = { st with
      mode := .run, steps := st.steps + 1, frames := { b.frame with point := b.next } :: callers } := by
    rw [ctx.reduced.resumed]
    simp only [Strand.goto, stFrames]
  refine ⟨u, cut.chain, ?_, { t₀ with frames := frames.drop ids.length ++ resume, steps := s' },
    ?_, ?_⟩
  · intro o yo
    rcases Classical.em (∃ z ∈ ids, z <+: o) with under | away
    · exact (cut.inside o under).symm
    · have apart : ∀ z ∈ ids, ¬ z <+: o := fun z hz zo => away ⟨z, hz, zo⟩
      exact (started.outside o yo apart).trans (cut.outside o apart).symm
  · rw [← ctx.paused.id]
    exact hs
  · refine memberControl_of ?_ ctx.reduced.running t₀done
      ((congrArg Strand.reach resumed).trans (ctx.available.reach.trans t₀reach.symm))
      ((congrArg Strand.pending resumed).trans ctx.available.pending) t₀pending
      (congrArg Strand.mode resumed) t₀mode
      (ctx.reduced.id.trans ((Lineage.foundId ht₀).trans ctx.paused.id).symm)
      ((congrArg Strand.member resumed).trans (stMember.trans sMember))
      (xMember.trans tMember)
      ((congrArg Strand.resultTo resumed).trans (stResult.trans sResult))
      (xResult.trans tResult)
    show t.frames = frames.drop ids.length ++ resume
    rw [dropAll, List.nil_append, hresume]
    exact congrArg Strand.frames resumed

end Kernel
