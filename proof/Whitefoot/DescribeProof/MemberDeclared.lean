module

public import Whitefoot.DescribeProof.MemberNesting
public import Whitefoot.DescribeProof.MemberRoles
public import Whitefoot.DescribeProof.MemberSavedPrefix
public import Whitefoot.DescribeProof.RowBorrows
public import Whitefoot.DescribeProof.MemberRowTargets

/-!
# The targets a source reference keeps are declared outside later members (part L8, #2350)

A new reference starts at an owned binding in scope where its row runs. Each
statement of a run that does not enclose the running activation's region sees
that binding outside itself (`Fine`). An activation's function and region stay
as they are, so this holds of the target for as long as a value names it.

`declaredTargets` follows it along the actual execution, launches and members
included: a member's row names the binding in the activation its name stands
for (`home_fine`), a call begun as a member names it in its caller's
(`called_fine`), and what a launch or a hand-back passes on was stored before.
The private arguments of a launch are left out. They may name a reference
variable, and no source row reads one as a variable of its own.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open RowReasons SourceJoins RunRegions RowTargets ReadyArrivalsProof

/-! ## Reference variables are source bindings -/

section Names

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {n : String}

theorem reference_root (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {k : Nat}
    (is : isReference fn k n = true) : n ∈ bindingRoots fn := by
  cases k with
  | zero => cases is
  | succ k =>
    rw [isReference] at is
    rcases Bool.or_eq_true_iff.mp is with param | body
    · obtain ⟨d, rfl, _⟩ := RootTypes.decl_derived reads hf
      obtain ⟨p, hp, mine⟩ := List.mem_filterMap.1 (List.contains_iff_mem.mp param)
      refine List.mem_append_left _ (List.mem_filterMap.2 ⟨p, hp, ?_⟩)
      split at mine
      · exact mine
      · cases mine
    · obtain ⟨q, hq, at_⟩ := List.any_eq_true.mp body
      split at at_
      · cases at_
      · rename_i s stands
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩)
        rw [stands]
        rcases Bool.or_eq_true_iff.mp at_ with own | block
        · obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp own).1
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp eq⟩))
        · obtain ⟨j, hj, any⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp block).2
          obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp any
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr ⟨x, hx, beq_iff_eq.mp eq⟩⟩))

theorem reference_free (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {k : Nat}
    (is : isReference fn k n = true) : ArgFree n :=
  bindingNotInput reads hf (reference_root reads hf is)

end Names

/-! ## What each member sees of a target -/

variable {c : SiteCode} {pt : SourcePt} {x : Frame SourcePt} {fn : SourceFn} {pi₀ : PosInfo} {n : String}

/-- The function an activation runs and the region of the member it is. -/
def placeOf (c : SiteCode) (pt : SourcePt) : Option SourceFn × Option SPos := (fnOf c pt, regionOf pt)

/-- An owned name that each run statement around no part of the region sees
outside itself. -/
def Fine (c : SiteCode) (t : Option SourceFn × Option SPos) (n : String) : Prop :=
  ∀ fn, t.1 = some fn → isReference fn ((fnPositions fn).length + 1) n = false ∧
    ∀ P, Statement c fn P → ∀ pi, posInfo fn P = some pi →
      (∃ r, t.2 = some r ∧ P <+: r) ∨ n ∈ namesOutside fn P pi.here

theorem fnOf_here (good : c.Good pt) (uncalled : pt.callAct? = none) (phase : pt.phase ≠ memberReturnPhase) :
    fnOf c pt = c.base.source.fn? pt.fn := by
  unfold fnOf
  rw [memberOf_uncalled uncalled]
  cases inside : pt.inside with
  | none => rfl
  | some w =>
    show c.base.source.fn? w.fn = c.base.source.fn? pt.fn
    unfold SiteCode.Good at good
    cases role : pt.caller with
    | none => simp [SourcePt.inside, role] at inside
    | some who =>
      cases who with
      | call _ => simp [SourcePt.inside, role] at inside
      | member v =>
        simp only [SourcePt.inside, role, Option.some.injEq] at inside
        subst inside
        simp only [role] at good
        exact (good.2 phase).2.2.1.symm
      | launch _ _ v =>
        simp only [SourcePt.inside, role] at inside
        simp only [role] at good
        exact (good.2.2 w inside).1.2.1.symm

private theorem stands_at {q : SPos} (info : posInfo fn q = some pi₀) : ∃ t, stmtAt fn.body q = some t := by
  unfold posInfo at info
  obtain ⟨t, at_, _⟩ := Option.map_eq_some_iff.mp info
  exact ⟨t, at_⟩

/-- A name the running activation's own row starts a reference at. -/
theorem owner_fine (found : c.base.source.fn? pt.fn = some fn) (good : c.Good pt)
    (stay : Stay c.sites c.base.source pt) (uncalled : pt.callAct? = none) (phase : pt.phase ≠ memberReturnPhase)
    (info : posInfo fn pt.pos = some pi₀) (owner : Owner fn pt.pos n) : Fine c (placeOf c pt) n := by
  intro fn' is
  have is : fnOf c pt = some fn' := is
  rw [fnOf_here good uncalled phase, found] at is
  cases is
  refine ⟨owner.2, fun P st pi info' => ?_⟩
  obtain ⟨x, look⟩ := owner.1
  obtain ⟨t, at_⟩ := stands_at info
  rcases scopeOutside at_ info' (StateProof.mem_of_lookup _ look) with out | ⟨under, ne⟩
  · exact .inr out
  · obtain ⟨b, i, s, k, led, lt, rfl⟩ := st
    have H := stay.outside fn found uncalled phase
    have nm : fn.name = pt.fn := by simpa using List.find?_some found
    rw [← nm] at H
    rcases H.runs b i s led k lt under with ⟨g, region, inner⟩ | ⟨here, _⟩
    · refine .inl ⟨g, ?_, inner⟩
      show regionOf pt = some g
      rw [regionOf_uncalled uncalled]
      exact region
    · have here : pt.pos = b ++ [i + k] := here
      exact absurd here.symm ne

/-- A member that is a call names a binding of the frame that launched it. -/
theorem called_fine (u : Under c pt x) {a : ActId} (called : pt.callAct? = some a)
    (found : c.base.source.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi₀)
    (owner : Owner fn pt.pos n) : x.act = a ∧ Fine c (placeOf c x.point) n := by
  have of : pt.memberOf = some (pt.fn, pt.pos, a) := by simp only [SourcePt.memberOf, called]
  have none_ : pt.inside = none := by
    have role := called_role called
    simp only [SourcePt.inside, role]
  obtain ⟨act, free⟩ := u.call _ _ _ of none_
  refine ⟨act, fun fn' is => ?_⟩
  have is : fnOf c x.point = some fn' := is
  have near := u.near _ _ _ of
  rw [found, is] at near
  cases near
  refine ⟨owner.2, fun P st pi info' => ?_⟩
  obtain ⟨x', look⟩ := owner.1
  obtain ⟨t, at_⟩ := stands_at info
  rcases scopeOutside at_ info' (StateProof.mem_of_lookup _ look) with out | ⟨under, ne⟩
  · exact .inr out
  · have region : regionOf pt = some pt.pos := by unfold regionOf; rw [of]; rfl
    rcases u.nested fn is _ region P st under with same | ⟨o, outer, _⟩
    · exact absurd same ne
    · rw [regionOf_uncalled u.uncalled, free] at outer
      cases outer

private theorem seen_key {w : MemberAt} {own : ActId} (ne : w.home own n ≠ own) : n ∈ w.seen.map Prod.fst := by
  unfold MemberAt.home at ne
  split at ne
  · exact absurd rfl ne
  · cases look : w.seen.lookup n with
    | none =>
      rw [look] at ne
      exact absurd rfl ne
    | some a => exact List.mem_map.mpr ⟨(n, a), StateProof.mem_of_lookup _ look, rfl⟩

/-- A name stands for a binding of a frame below, in whose region it is as
good a target. -/
theorem home_fine : ∀ {fs : Frames}, Stacked (Nested c) fs → ∀ {g : Frame SourcePt}, g ∈ fs →
    g.point.callAct? = none → Fine c (placeOf c g.point) n →
      ∃ h ∈ fs, h.act = homeIn g.point.inside g.act n ∧ Fine c (placeOf c h.point) n
  | [], _, _, mem, _, _ => by cases mem
  | k :: rest, stack, g, mem, uncalled, fine => by
    rcases List.mem_cons.mp mem with rfl | deep
    · cases inside : g.point.inside with
      | none => exact ⟨g, List.mem_cons_self, rfl, fine⟩
      | some w =>
        by_cases own : w.home g.act n = g.act
        · exact ⟨g, List.mem_cons_self, own.symm, fine⟩
        have of : g.point.memberOf = some (w.fn, w.region, w.base) := by
          rw [memberOf_uncalled uncalled, inside]
          rfl
        obtain ⟨_, x, hx, u⟩ := stack.1 (by rw [of]; exact Option.some_ne_none _)
        obtain ⟨ns, seen⟩ := (u.parent w inside).seen
        have moved := (MemberInputs.home (own := g.act) seen n).resolve_left own
        have region : regionOf g.point = some w.region := by unfold regionOf; rw [of]; rfl
        have next : Fine c (placeOf c x.point) n := by
          intro fn' is
          have mine : fnOf c g.point = some fn' := by
            unfold fnOf
            rw [of]
            exact (u.near _ _ _ of).trans is
          obtain ⟨owned, away⟩ := fine fn' mine
          refine ⟨owned, fun P st pi info => ?_⟩
          rcases away P st pi info with ⟨r, at_, under⟩ | out
          · have at_ : regionOf g.point = some r := at_
            rcases u.nested fn' is r at_ P st under with same | below
            · right
              have eq : P = w.region := same.trans (Option.some.inj (at_.symm.trans region))
              subst eq
              exact u.seen fn' is w inside st pi info n (seen_key own)
            · exact .inl below
          · exact .inr out
        obtain ⟨h, hh, act, done⟩ := home_fine stack.2 hx u.uncalled next
        exact ⟨h, List.mem_cons_of_mem _ hh, act.trans moved.symm, done⟩
    · obtain ⟨h, hh, done⟩ := home_fine stack.2 deep uncalled fine
      exact ⟨h, List.mem_cons_of_mem _ hh, done⟩

/-! ## The names an activation of a machine may be a target by -/

/-- Each frame of the activation, at the point it goes on at, has the name as
a target its members see. -/
def Declared (c : SiteCode) (m : Machine SourcePt) (a : ActId) (n : String) : Prop :=
  ∀ y ∈ m.strands, ∀ t, (a, t) ∈ MemberRoles.rolesBy (placeOf c) y.mode y.frames → Fine c t n

variable {m : Machine SourcePt} {y : Strand SourcePt} {f : Frame SourcePt} {fs : Frames}

private theorem role_mem (mode : y.mode = .run) (hf : f ∈ y.frames) :
    (f.act, placeOf c f.point) ∈ MemberRoles.rolesBy (placeOf c) y.mode y.frames := by
  rw [mode]
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

theorem Declared.frame (inv : FrameReach.Struct m) (hy : y ∈ m.strands) (mode : y.mode = .run) (hf : f ∈ y.frames)
    (fine : Fine c (placeOf c f.point) n) : Declared c m f.act n := by
  intro z hz t ht
  rw [← MemberRoles.oneRole inv hy hz (role_mem mode hf) ht]
  exact fine

variable {b : Started SiteCode} {env : Env} {ty : SourceTyping} {src : StepSource} {u last : Machine SourcePt}

/-- The function and the region of an activation stay through every row. -/
theorem places_keep (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) :
    MemberRoles.RowsKeep b (placeOf b.code) (fun _ => True) := by
  intro f reach s t events ctl good row
  have follow := sitesFollow_of_formed formed
  have settle := siteCode_rowsSettle (c := b) accepts formed follow texts once
  have roles := MemberRoles.rowFollows settle ⟨ty, accepts, texts, once⟩ f reach s t events ctl good row
  have near := (own_execRow_finishes reach
    (rowAt_onward (c := b.code) (act := f.act) accepts formed follow texts good) row).1.on
  have same : ∀ q : SourcePt, q.memberOf = f.point.memberOf → (siteOwing b.code.base.source).near f.point q →
      placeOf b.code q = placeOf b.code f.point := by
    intro q eq there
    have there : b.code.base.source.fn? q.fn = b.code.base.source.fn? f.point.fn := there
    unfold placeOf fnOf regionOf
    rw [eq, there]
  cases ctl <;> first
    | exact True.intro
    | exact ⟨same _ roles.1 (near _ (List.mem_singleton.mpr rfl)), fun _ _ => True.intro⟩
    | exact same _ roles (near _ (List.mem_singleton.mpr rfl))

theorem Declared.step {a : ActId} (settle : RowsSettle b b.code.Good)
    (keeps : MemberRoles.RowsKeep b (placeOf b.code) (fun _ => True)) (reach : Reaches b env (Machine.start b) m)
    (step : stepAt b env m src = some u) (live : u.ended = none) (old : FrameStep.Allocated m a)
    (h : Declared b.code m a n) : Declared b.code u a n := by
  intro y hy t ht
  obtain ⟨x, hx, _, mem⟩ := MemberRoles.priorRole settle keeps reach step live hy ht old
  exact h x hx t mem

/-! ## One row -/

private theorem site_args {prm : RowParams} {source : Source} {s : SourceSite} {inside : Option MemberAt} {act : ActId}
    {refs : List (String × Held)} {p : SPos} {e : SourcePt × List (String × Held)}
    (made : siteMember prm source s fn inside act refs p = .ok e) : ∀ z ∈ e.2, ArgFree z.1 → z ∈ refs := by
  unfold siteMember at made
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · cases made
  split at made
  · cases made
    intro z hz free
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
      exact absurd rfl (free k)
    · exact hz
  · cases made
    intro z hz free
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨k, _, rfl⟩ := MemberInputs.input rfl hz
      exact absurd rfl (free k)
    · exact hz

/-- A launch stores nothing, and passes on what the launcher's variables hold. -/
private theorem site_targets {S : ActId → String → Prop} {s : SourceSite} {r : StrandReach} {store t : Store}
    {evs : List RowEvent} {ctl : Control SourcePt} {act : ActId}
    (saved : MemberInputs.SavedRefs store (homeIn pt.inside act) pt.refs) (old : StoreOnly S store)
    (ran : execRow r (siteRow c.base.params c.base.source s pt act) store [] = .ok t evs ctl) :
    StoreOnly S t ∧ ∀ n h, (n, h) ∈ FrameReach.binds ctl → ArgFree n → Only S h := by
  have passed : ∀ z ∈ pt.refs, ArgFree z.1 → Only S z.2 := fun z hz free =>
    old _ _ (saved z hz) fun a n is => by
      cases is
      exact .inr free
  unfold siteRow at ran
  split at ran
  · cases ran
  split at ran
  · split at ran
    rotate_left
    · obtain ⟨rfl, _, rfl, _⟩ := Loop.prepared
        (k := fun refs => {pt with caller := some (.launch none refs pt.inside)}) ran
      exact ⟨old, fun _ _ mem => absurd mem List.not_mem_nil⟩
    split at ran
    · cases ran
    rename_i ms ok
    split at ran
    · cases ran
    simp only [execRow] at ran
    cases ran
    refine ⟨old, fun n h mem free => ?_⟩
    obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨p, _, made⟩ := SourceCopies.mapM_ok_mem ok e he
    exact passed _ (site_args made _ mem free) free
  · split at ran
    · simp only [execRow] at ran
      cases ran
      refine ⟨old, fun n h mem free => ?_⟩
      obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      rcases List.mem_cons.mp mem with own | mem
      · cases own
        exact owned_only _
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨j, _, eq⟩ := MemberInputs.input rfl mem
        cases eq
        exact absurd rfl (free j)
      · exact passed _ mem free
    · cases ran

variable {σ : StateSetting} {sp : SourceStateParams σ} {consts : List (String × Owned)}

/-- A row of the running frame keeps targets that members see, in the store and
in the arguments of a new activation. -/
theorem row_targets (formed : SitesFormed b.code)
    (store : BorrowsStorage b.code.base.source b.code.base.params)
    (reads : StateReading b.code.base.source b.code.base.params sp consts)
    (here : Located b.code m) (nest : Stacked (Nested b.code) y.frames) (hy : y ∈ m.strands) (mode : y.mode = .run)
    (fr : y.frames = f :: fs) (good : b.code.Good f.point) (stay : Stay b.code.sites b.code.base.source f.point)
    (saved : MemberInputs.SavedRefs m.store (homeIn f.point.inside f.act) f.point.refs)
    (old : StoreOnly (Declared b.code m) m.store) {t : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow y.reach (Code.rowAt b f.point f.act) m.store [] = .ok t evs ctl) :
    StoreOnly (Declared b.code m) t ∧
      ∀ n h, (n, h) ∈ FrameReach.binds ctl → ArgFree n → Only (Declared b.code m) h := by
  have straight := here.straight y hy
  have plainly : ∀ {row : Row SourcePt}, Forms (Declared b.code m) row →
      execRow y.reach row m.store [] = .ok t evs ctl → StoreOnly (Declared b.code m) t ∧
        ∀ n h, (n, h) ∈ FrameReach.binds ctl → ArgFree n → Only (Declared b.code m) h := by
    intro row forms run
    obtain ⟨kept, values⟩ := forms.run straight _ _ _ _ _ old run
    exact ⟨kept, fun _ h mem _ => values h (FrameReach.binds_passes mem)⟩
  have top : f ∈ y.frames := by rw [fr]; exact List.mem_cons_self
  change execRow y.reach (b.code.rowAt f.point f.act) m.store [] = _ at ran
  cases site : b.code.siteAt f.point with
  | some s =>
    simp only [SiteCode.rowAt, site] at ran
    exact site_targets saved old ran
  | none =>
    have whole := good
    unfold SiteCode.Good at good
    cases role : f.point.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role] at ran
      refine plainly (plain_forms fun _ fn found pi info => ?_) ran
      have steady := good_steady whole role
      have name : f.point.fn = fn.name := (by simpa using List.find?_some found : fn.name = f.point.fn).symm
      exact (point_fits store reads (List.mem_of_find?_eq_some found) name info).mono fun n owner =>
        Declared.frame here.inv hy mode top
          (owner_fine found whole stay (by simp only [SourcePt.callAct?, role]) steady.2.1 info owner)
    | some who =>
      cases who with
      | call a =>
        have called : f.point.callAct? = some a := by simp only [SourcePt.callAct?, role]
        simp only [role] at good
        have run := (Bool.and_eq_true_iff.mp good.2).1
        simp only [SiteCode.rowAt, site, role, run, ↓reduceIte] at ran
        rcases good.1 with entry | returned
        · have on : f.point.returnsMember = false := by
            simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
          have zero : (f.point.phase == 0) = true := by rw [entry]; decide
          simp only [on, zero, Bool.false_eq_true, ↓reduceIte] at ran
          have stack := nest
          rw [fr] at stack
          obtain ⟨_, x, hx, u⟩ := stack.1 (by simp [SourcePt.memberOf, called])
          have hx : x ∈ y.frames := by rw [fr]; exact List.mem_cons_of_mem _ hx
          refine plainly (callee_forms fun fn found pi info => ?_) ran
          have name : f.point.fn = fn.name := (by simpa using List.find?_some found : fn.name = f.point.fn).symm
          refine (point_fits store reads (List.mem_of_find?_eq_some found) name info).mono fun n owner => ?_
          obtain ⟨act, fine⟩ := called_fine u called found info owner
          rw [← act]
          exact Declared.frame here.inv hy mode hx fine
        · simp only [returned, ↓reduceIte] at ran
          exact plainly (row := .finish (.ret [])) (.finish no_values) ran
      | member w =>
        have uncalled : f.point.callAct? = none := by simp only [SourcePt.callAct?, role]
        have inside : f.point.inside = some w := by simp only [SourcePt.inside, role]
        have of : f.point.memberOf = some (w.fn, w.region, w.base) := by
          rw [memberOf_uncalled uncalled, inside]
          rfl
        have stack := nest
        rw [fr] at stack
        obtain ⟨origin, x, _, u⟩ := stack.1 (by rw [of]; exact Option.some_ne_none _)
        simp only [role] at good
        simp only [SiteCode.rowAt, site, role, good.1, ↓reduceIte] at ran
        split at ran
        · obtain ⟨rfl, handed⟩ := Loop.handBack straight ran
          refine ⟨handed_only (fun n mem => ?_) handed old, fun _ _ mem => absurd mem List.not_mem_nil⟩
          obtain ⟨fn, found⟩ : ∃ fn, b.code.base.source.fn? w.fn = some fn := by
            rcases Bool.or_eq_true_iff.mp good.1 with run | loop
            · obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp run
              simp only [Bool.and_eq_true, beq_iff_eq] at at_
              obtain ⟨fn, found, _⟩ := formed s hs
              exact ⟨fn, by rw [← at_.1.1]; exact found⟩
            · obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp loop).2
              simp only [Bool.and_eq_true, beq_iff_eq] at at_
              obtain ⟨fn, found, _⟩ := formed s hs
              exact ⟨fn, by rw [← at_.1.1]; exact found⟩
          exact reference_free reads (List.mem_of_find?_eq_some found)
            (u.bound fn ((u.near _ _ _ of).symm.trans found) w inside n (List.mem_filter.mp mem).1)
        · rename_i on
          have phase : f.point.phase ≠ memberReturnPhase := by simpa using on
          have move : ∀ n, Fine b.code (placeOf b.code f.point) n → Declared b.code m (w.home f.act n) n := by
            intro n fine
            obtain ⟨h, hh, act, fine⟩ := home_fine nest top uncalled fine
            have act : h.act = w.home f.act n := by rw [act, inside]; rfl
            rw [← act]
            exact Declared.frame here.inv hy mode hh fine
          refine plainly (member_forms (N := fun n => Fine b.code (placeOf b.code f.point) n)
            (fun same => origin (by rw [same])) (fun n own => move n (own y hy _ (role_mem mode top))) move
            (plain_forms fun _ fn found pi info => ?_)) ran
          have name : f.point.fn = fn.name := (by simpa using List.find?_some found : fn.name = f.point.fn).symm
          exact marking_fits ((point_fits (pt := { f.point with caller := none }) store reads
            (List.mem_of_find?_eq_some found) name info).mono fun n owner =>
              .inr ⟨rfl, owner_fine found whole stay uncalled phase info owner⟩)
      | launch _ _ _ =>
        simp only [role] at good
        rw [site] at good
        exact absurd good.1 (by simp)

/-! ## Along an execution -/

private theorem namedOf {v : Held} {p : Place} (hp : p ∈ v.places) : p.root ∈ v.rootsNamed := by
  cases v with
  | owned => cases hp
  | ref q keys =>
    change p ∈ q :: keys at hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
  | range base es keys =>
    change p ∈ es ++ base.toPlace :: keys at hp
    rcases List.mem_append.mp hp with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem h))
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem h))

/-- The entry's caller, or the entry itself, has the first activation. -/
private theorem first_allocated (reach : Reaches b env (Machine.start b) m) : FrameStep.Allocated m ([], 0) := by
  refine reaches_invariant (fun x : Machine SourcePt => FrameStep.Allocated x ([], 0)) ?_ ?_ reach
  · refine (FrameStep.inv_start (P := SourcePt) b).acts _ ?_
    show (([], 0) : ActId) ∈ (Code.entryStart (P := SourcePt) b).acts
    unfold EntryStart.acts
    cases (Code.entryStart (P := SourcePt) b).caller.isEmpty <;> simp
  · intro a t src before had step
    exact FrameReach.allocated_grows (FrameReach.struct_reaches before).inv step had

theorem targets_start (entry : (Code.entryStart (P := SourcePt) b).Formed) :
    StoreOnly (Declared b.code (Machine.start b)) (Machine.start b : Machine SourcePt).store := by
  intro r h read _ p hp a n root
  rcases Machine.start_root?_some read with held | ⟨_, _, _, _, rfl⟩
  · cases held with
    | arg hx =>
      have allowed := entry.refs _ hx p (List.mem_append.mp hp)
      obtain ⟨rfl, mem⟩ := EntryStart.admits_binding allowed root
      refine ⟨.inl rfl, fun y hy t ht => ?_⟩
      cases List.mem_singleton.mp hy
      have same := List.mem_singleton.mp ht
      have act : (([], 0) : ActId) = (Code.entryStart (P := SourcePt) b).act := congrArg Prod.fst same
      refine absurd act.symm (FrameReach.Lends.act_ne ⟨rfl, fun empty => ?_⟩)
      rw [empty] at mem
      cases mem
    | caller | object => cases hp
  · cases hp

theorem targets_step (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (store : BorrowsStorage b.code.base.source b.code.base.params)
    (reads : StateReading b.code.base.source b.code.base.params sp consts)
    (rows : RowsStayLocalIn b env last) (reach : Reaches b env (Machine.start b) m)
    (step : stepAt b env m src = some u) (rest : Reaches b env u last) (none_ : NoneTaken m) (live : u.ended = none)
    (copies : Copies.All m) (targets : Targets b env m) (old : StoreOnly (Declared b.code m) m.store) :
    StoreOnly (Declared b.code u) u.store := by
  have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
  have here := located accepts formed texts once reach none_
  have given := supplied rows targets.refs reach step rest
  suffices kept : ∀ r h, u.store.root? r = some h → (∀ a n, r = .binding a n → Readable a n) → h.places ≠ [] →
      Only (Declared b.code m) h by
    intro r h read free p hp a n root
    obtain ⟨plain, was⟩ := kept r h read free (fun empty => by rw [empty] at hp; cases hp) p hp a n root
    have known := targets.numbered.before targets.refs reach step given read a n (root ▸ namedOf hp)
    exact ⟨plain, was.step settle (places_keep accepts formed texts once) reach step live known⟩
  intro r h read free some_
  rcases FrameReach.takenWithRows here.inv.inv here.inv.nd here.inv.org step with
    ⟨_, eq⟩ | ⟨x, X, added, gone, B, look, _, more⟩
  · rw [eq] at read
    exact old r h read free
  rcases (more (given x look)).1 r h read some_ with was | ⟨a, ks, A, d, k, _, _, rfl, _, _, row⟩
  · exact old r h was free
  obtain ⟨f, fs, t, evs, ctl, frames, mode, ran, source⟩ := row
  have hx : x ∈ m.strands := List.mem_of_find?_eq_some look
  obtain ⟨good, stay⟩ := (SourceStops.settled (rowsStay accepts formed texts once) reach x hx).1 f
    (by rw [frames]; exact List.mem_cons_self)
  obtain ⟨kept, passed⟩ := row_targets formed store reads here (nested accepts formed texts once reach none_ hx) hx mode
    frames good stay ((copies x hx).saved mode frames) old ran
  rcases source with stored | ⟨fresh, bound⟩
  · exact kept _ _ stored free
  · refine passed k h bound ((free d k rfl).resolve_left fun first => fresh ?_)
    rw [first]
    exact first_allocated reach

/-- Every reference stored at a machine of the actual execution, a launch's
private arguments aside, names owned bindings that each member not around their
activation sees outside itself. -/
theorem declaredTargets {ms : Nat → Machine SourcePt} {j : Nat}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (store : BorrowsStorage b.code.base.source b.code.base.params)
    (reads : StateReading b.code.base.source b.code.base.params sp consts)
    (entry : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env (ms j)) (run : RunTo b env ms j)
    (none_ : NoneTaken (ms j)) (live : (ms j).ended = none) :
    StoreOnly (Declared b.code (ms j)) (ms j).store := by
  suffices ∀ i, i ≤ j → StoreOnly (Declared b.code (ms i)) (ms i).store from this j (Nat.le_refl _)
  intro i
  induction i with
  | zero =>
    intro _
    rw [run.1]
    exact targets_start entry
  | succ i ih =>
    intro le
    have prior := Nat.le_of_lt (show i < j from le)
    obtain ⟨src, step⟩ := run.2 i le
    have ra := run.started prior
    have rest := run.reaches le (Nat.le_refl j)
    have early := none_.before ra (run.reaches prior (Nat.le_refl j))
    have running : (ms (i + 1)).ended = none := by
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · rw [eq]
        exact live
      · obtain ⟨_, next⟩ := run.2 _ lt
        exact running_of_stepAt next
    obtain ⟨copies, targets⟩ := copiesAndTargets accepts formed texts once entry
      (MemberRestriction.localRows (run.reaches prior (Nat.le_refl j)) rows) (run.before prior) early
      (running_of_stepAt step)
    exact targets_step accepts formed texts once store reads rows ra step rest early running copies targets (ih prior)

#print axioms home_fine
#print axioms places_keep
#print axioms declaredTargets

end Kernel.DescribeProof.MemberStacks
