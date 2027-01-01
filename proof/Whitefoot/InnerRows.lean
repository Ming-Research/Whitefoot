module

public import Whitefoot.JoinFrames
public import Whitefoot.SourceCopies

/-! # The statements of a member that run inside an inner site's member (#2409)

A site launched in a member of another has members of its own. Until they are
joined, each row of the enclosing member's own statements that runs below one of
them stands in the region of that one (`Aligned.inner_row`, `Inputs.standing`). So
what the reading tells of that row's statement it tells at the site's launch too
(`tells_within`).

Nothing here formalizes a sentence of the specification: it is proof machinery for
the statements of `StatementCover.lean`.
-/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep DescribeProof.MemberStacks RowReasons SourceJoins

variable {ms : Ledger} {c : Started SiteCode} {ty : SourceTyping} {env : Env} {m : Machine SourcePt}
  {s y z : StrandId} {st : Strand SourcePt} {f g h : Frame SourcePt} {fs : Frames} {w₀ : MemberAt} {q : SourcePt}

/-! ## Each point of a member lies in the member's region -/

/-- A point of a member that is no call lies in the member's region: the point it
returns from stands at the region itself. -/
def Under (q : SourcePt) : Prop := ∀ w, q.inside = some w → w.region <+: q.pos

theorem under_free (free : q.memberOf = none) : Under q := fun _ here => (member_inside here free).elim

theorem under_next (w : MemberAt) (q : SourcePt) : Under (w.next q) := by
  intro v here
  rw [next_inside] at here
  cases here
  unfold MemberAt.next
  split
  · rename_i within
    have pre := List.isPrefixOf_iff_prefix.mp within
    split <;> exact pre
  · exact List.prefix_refl _

theorem under_back (inside : Option MemberAt) (plain : q.caller = none) : Under (backTo inside q) := by
  cases inside with
  | none => exact under_free (memberOf_plain plain)
  | some w => exact under_next w q

/-- Where a row goes on, and what it launches, lies in the region of its member. -/
def Goes (ctl : Control SourcePt) : Prop :=
  (∀ n ∈ ctl.continuations, Under n) ∧
    ∀ es cells next, ctl = .overlap es cells next → ∀ e ∈ es, Under e.1

private theorem finishes : ∀ row : Row SourcePt, RowFinishes (fun _ => True) row := by
  intro row
  induction row with
  | read p k ih => exact .read p k ih
  | consume p k mark ih => exact .consume p k ih
  | write p v n ih => exact .write p v n ih
  | claim p u k ih => exact .claim p u k ih
  | outside why => exact .outside why
  | finish c => exact .finish c True.intro

private theorem member_goes (w : MemberAt) (own : ActId) (k : Control SourcePt) : Goes (w.control own k) := by
  refine ⟨fun n mem => ?_, fun _ _ _ eq e mem => ?_⟩
  · cases k with
    | ret | tail | endExecution => exact (List.not_mem_nil mem).elim
    | goto | call | start | join | joinOne | overlap | create | share | close | scopeExit | atomicBegin
    | atomicEnd | host | input =>
      obtain rfl := List.mem_singleton.mp mem
      exact under_next w _
  · cases k with
    | overlap ms cs q =>
      cases eq
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
      exact under_next w _
    | goto | call | start | join | joinOne | ret | tail | endExecution | create | share | close | scopeExit
    | atomicBegin | atomicEnd | host | input => cases eq

private theorem site_goes {code : SiteCode} {σ : SourceSite} (site : code.siteAt f.point = some σ)
    (good : code.Good f.point) :
    RowFinishes Goes (siteRow code.base.params code.base.source σ f.point f.act) := by
  have launch : ∀ (ms : List (SourcePt × List (String × Held))) (cells : List Cell) (q : SourcePt),
      q.caller = none → (∀ e ∈ ms, Under e.1) → Goes (.overlap ms cells (backTo f.point.inside q)) := by
    intro ms cells q plain each
    refine ⟨fun n mem => ?_, fun _ _ _ eq => ?_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact under_back _ plain
    · cases eq
      exact each
  unfold siteRow
  split
  · exact .outside _
  split
  · split
    rotate_left
    · refine readRefs_finishes _ (fun refs => .finish _ ⟨fun n mem => ?_, fun _ _ _ eq => by cases eq⟩) _ _
      obtain rfl := List.mem_singleton.mp mem
      intro w here
      exact ((launching site good).inside w here).2.2
    split
    · exact .outside _
    rename_i ms ok
    split
    · exact .outside _
    refine .finish _ (launch _ _ _ rfl fun e he => ?_)
    obtain ⟨p, _, made⟩ := SourceCopies.mapM_ok_mem ok e he
    obtain ⟨_, _, ⟨_, _, eq⟩ | eq⟩ := siteMember_entry made
    · rw [eq]
      intro w here
      cases here
    · rw [eq]
      exact under_next _ _
  · split
    · refine .finish _ (launch _ _ _ rfl fun e he => ?_)
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
      exact under_next _ _
    · exact .outside _

theorem Inputs.under (i : Inputs c ty) {r : StrandReach} {before store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} (good : c.code.Good f.point)
    (row : execRow r (Code.rowAt c f.point f.act) before [] = .ok store events ctl) : ctl.Settled Under := by
  obtain ⟨settled, roles⟩ := i.rows good row
  have goes : Goes ctl ∨ (f.point.inside = none ∧
      ctl.Leads (fun q => q.memberOf = none) (fun q => SameRole q f.point)) := by
    cases site : c.code.siteAt f.point with
    | some σ =>
      change execRow r (c.code.rowAt f.point f.act) before [] = _ at row
      simp only [SiteCode.rowAt, site] at row
      exact .inl (own_execRow_finishes r (site_goes site good) row)
    | none =>
      cases role : f.point.caller with
      | none =>
        exact .inr ⟨by simp only [SourcePt.inside, role],
          nonSiteRoles (b := c) (f := f) i.accepts i.texts i.once good site row settled⟩
      | some v =>
        cases v with
        | call a =>
          exact .inr ⟨by simp only [SourcePt.inside, role],
            nonSiteRoles (b := c) (f := f) i.accepts i.texts i.once good site row settled⟩
        | launch range refs inside =>
          unfold SiteCode.Good at good
          simp [role, site] at good
        | member w =>
          unfold SiteCode.Good at good
          simp only [role] at good
          change execRow r (c.code.rowAt f.point f.act) before [] = _ at row
          simp only [SiteCode.rowAt, site, role, good.1, ↓reduceIte] at row
          refine .inl ?_
          split at row
          · exact own_execRow_finishes r (w.handBack_finishes f.act
              (Q := Goes) ⟨fun n mem => (List.not_mem_nil mem).elim, fun _ _ _ eq => by cases eq⟩) row
          · exact own_execRow_finishes r (w.row_finishes f.act (fun k _ => member_goes w f.act k) (finishes _)) row
  rcases goes with goes | ⟨outside, regular⟩
  · rcases roles with regular | ⟨es, cells, next, rfl, _, _⟩
    · cases ctl with
      | goto next | join next | joinOne _ next | create _ _ _ _ next | share _ _ next | scopeExit _ _ next
      | atomicEnd next | host _ _ _ _ _ next =>
        exact goes.1 next List.mem_cons_self
      | call entry _ _ next | start entry _ _ next _ => exact ⟨under_free regular.1, goes.1 next List.mem_cons_self⟩
      | atomicBegin _ _ next => exact ⟨settled.1, goes.1 next List.mem_cons_self⟩
      | tail => exact under_free regular
      | ret | endExecution => exact True.intro
      | overlap | close | input => exact regular.elim
    · exact ⟨goes.2 _ _ _ rfl, goes.1 next List.mem_cons_self⟩
  · have on : ∀ n : SourcePt, SameRole n f.point → Under n := by
      intro n same w here
      cases here.symm.trans (same.2.trans outside)
    cases ctl with
    | goto | join | joinOne | create | share | scopeExit | atomicEnd | host => exact on _ regular
    | call | start => exact ⟨under_free regular.1, on _ regular.2⟩
    | atomicBegin => exact ⟨settled.1, on _ regular.2⟩
    | tail => exact under_free regular
    | ret | endExecution => exact True.intro
    | overlap | close | input => exact regular.elim

private theorem settled_both {G G' : SourcePt → Prop} {ctl : Control SourcePt} (one : ctl.Settled G)
    (two : ctl.Settled G') : ctl.Settled fun q => G q ∧ G' q := by
  cases ctl with
  | call | start => exact ⟨⟨one.1, two.1⟩, ⟨one.2, two.2⟩⟩
  | overlap => exact ⟨fun e he => ⟨one.1 e he, two.1 e he⟩, ⟨one.2, two.2⟩⟩
  | atomicBegin => exact ⟨one.1, ⟨one.2, two.2⟩⟩
  | ret | endExecution => exact True.intro
  | goto | join | joinOne | create | share | scopeExit | atomicEnd | host | tail => exact ⟨one, two⟩
  | close | input => exact one.elim

/-- Each frame of a reached machine stands at a point of the code, in the region of
its member. -/
theorem Inputs.standing (i : Inputs c ty) (reach : Reaches c env (Machine.start c) m) {x : Strand SourcePt}
    (look : m.strand? s = some x) (mem : f ∈ x.frames) : c.code.Good f.point ∧ Under f.point := by
  have settle := siteCode_rowsSettle (c := c) i.accepts i.formed (sitesFollow_of_formed i.formed) i.texts i.once
  have all := SourceStops.settled_of_run (c := c) (env := env) (G := fun q => c.code.Good q ∧ Under q)
    ⟨settle.entry, under_free (memberOf_plain c.code.entry_caller)⟩
    (fun _ _ _ _ _ _ _ _ point row => settled_both (i.rows point.1 row).1 (i.under point.1 row)) reach
  exact (all x (List.mem_of_find?_eq_some look)).1 f mem

/-! ## A row below an inner member -/

/-- Each frame on a line reads above its origin. -/
theorem Aligned.read_above (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) (mem : h ∈ lineOf m s) :
    h.readAct.1 <+: h.origin := by
  cases called : h.point.callAct? with
  | none =>
    have read : h.readAct = reaching h.point.inside h.act := by
      show h.point.callAct?.getD _ = _
      rw [called]
      rfl
    rw [read]
    exact (ok.reaching_above reach look live _ h (Nat.lt_succ_self _) mem).1
  | some a =>
    have some_ : h.point.memberOf ≠ none := by
      intro free
      simp [SourcePt.memberOf, called] at free
    obtain ⟨g, there, ⟨d, at_⟩, _, _, out⟩ := ok.launcher reach _ look live (shorter_room m s) h mem some_
    have read : h.readAct = a := by
      show h.point.callAct?.getD _ = _
      rw [called]
      rfl
    rw [read, (out a called).1, line_origin (FrameReach.struct_reaches reach) there, at_]
    exact List.prefix_append _ _

/-- Where a row is one of member `y`'s own statements, it is not read below a strand
that runs inside `y`. -/
theorem Chain.row_out (pre : y <+: z) (ne : y ≠ z) : ∀ {l : Frames}, Chain c l →
    (∀ g ∈ l, g.readAct.1 <+: g.origin) → (∀ g ∈ l, g.act.1 = g.origin) → (∃ g ∈ l, g.act = (y, 0)) →
    ((l.filter fun g => y.isPrefixOf g.origin).takeWhile (·.act != (y, 0))).all (·.point.memberRole) = true →
    ∀ h rest, l = h :: rest → ¬ z <+: h.readAct.1 := by
  intro l
  induction l with
  | nil => exact fun _ _ _ _ _ _ _ eq => by cases eq
  | cons v rest ih =>
    intro ch above org present through h rest' eq
    cases eq
    intro low
    have up := above v List.mem_cons_self
    by_cases own : v.act = (y, 0)
    · have home := org v List.mem_cons_self
      rw [own] at home
      rw [← home] at up
      have back := low.trans up
      exact ne (pre.eq_of_length (Nat.le_antisymm pre.length_le back.length_le))
    · obtain ⟨g, mem, at_⟩ := present
      have below : g ∈ rest := (List.mem_cons.mp mem).resolve_left fun same => own (same ▸ at_)
      have under : y.isPrefixOf v.origin = true := List.isPrefixOf_iff_prefix.mpr (pre.trans (low.trans up))
      rw [List.filter_cons, ite_eq_left under] at through
      simp only [↓reduceIte, List.takeWhile_cons, bne_iff_ne.mpr own, List.all_cons, Bool.and_eq_true] at through
      cases rest with
      | nil => cases below
      | cons u more =>
        refine ih ch.rest (fun g hg => above g (List.mem_cons_of_mem _ hg))
          (fun g hg => org g (List.mem_cons_of_mem _ hg)) ⟨g, below, at_⟩ through.2 u more rfl ?_
        rw [← ch.2.2.1 (role_iff.mp through.1) u more rfl]
        exact low

/-- A row of member `y`'s own statements that runs below the member `z` of a site
inside `y` stands in `z`'s region. -/
theorem Aligned.inner_row (ok : Aligned ms c m) (reach : Reaches c env (Machine.start c) m)
    (look : m.strand? s = some st) (live : st.completed = false) (frames : st.frames = h :: fs)
    (row : m.rowOf y s (y, 0) h = true) (pre : y <+: z) (ne : y ≠ z) (under : z <+: h.origin)
    (based : ∀ g ∈ lineOf m s, g.act = (z, 0) → g.point.inside = some w₀) :
    ∃ w, h.point.inside = some w ∧ w₀.region <+: w.region := by
  have shape : lineOf m s = h :: (fs ++ if st.member then m.frameLine m.strands.length st.starter else []) := by
    show m.frameLine (m.strands.length + 1) s = _
    simp only [Machine.frameLine, look, frames, List.cons_append]
  have head : h ∈ lineOf m s := by rw [shape]; exact List.mem_cons_self
  have org : ∀ g ∈ lineOf m s, g.act.1 = g.origin := fun _ mem => line_origin (FrameReach.struct_reaches reach) mem
  have out : ¬ z <+: h.readAct.1 := by
    unfold Machine.rowOf at row
    simp only [Bool.and_eq_true, List.any_eq_true] at row
    obtain ⟨⟨_, g, mem, at_⟩, through⟩ := row
    exact Chain.row_out pre ne (ok.line (m.strands.length + 1) look live)
      (fun _ mem => ok.read_above reach look live mem) org ⟨g, (List.mem_filter.mp mem).1, beq_iff_eq.mp at_⟩ through h _ shape
  cases called : h.point.callAct? with
  | none =>
    have read : h.readAct = reaching h.point.inside h.act := by
      show h.point.callAct?.getD _ = _
      rw [called]
      rfl
    rw [read] at out
    obtain ⟨v, on, enc⟩ := ok.climb reach look live _ h (Nat.lt_succ_self _) head under out
    obtain ⟨w₁, w, one, two, _, region⟩ := enc.regions
    cases one.symm.trans (based v on enc.act)
    exact ⟨w, two, region⟩
  | some a =>
    have some_ : h.point.memberOf ≠ none := by
      intro free
      simp [SourcePt.memberOf, called] at free
    obtain ⟨g, there, ⟨d, at_⟩, own, _, launched⟩ := ok.launcher reach _ look live (shorter_room m s) h head some_
    have read : h.readAct = a := by
      show h.point.callAct?.getD _ = _
      rw [called]
      rfl
    rw [read, (launched a called).1, org g there] at out
    rw [at_] at under
    have same : z = h.origin := ((List.prefix_concat_iff.mp under).resolve_right out).trans at_.symm
    have inside := based h head (by rw [own, same])
    have role := called_role called
    simp [SourcePt.inside, role] at inside

/-! ## What the reading tells there -/

/-- What is told of a statement in the region of one of a site's members is told
where the site is launched. -/
theorem tells_within {code : SiteCode} {pt : SourcePt} {σ : SourceSite} (site : code.siteAt pt = some σ)
    (good : code.Good q) (at_ : Under q) {w : MemberAt} (inside : q.inside = some w)
    (mem : ∃ r ∈ σ.regions, r <+: w₀.region) (pre : w₀.region <+: w.region) (x : MemberCtx) {a : FootAccess SitePlace} (told : a ∈ code.tells x q) :
    a ∈ code.tells x pt := by
  have here : code.launching? pt = some σ := by
    unfold SiteCode.launching?
    rw [site]
    rfl
  have low := pre.trans (at_ w inside)
  have lift : ∀ p, p ∈ x.member.positions x.f → w₀.region <+: p → a ∈ x.statementAccesses p →
      a ∈ code.tells x pt := by
    intro p stands within listed
    obtain ⟨r, region, above⟩ := mem
    unfold SiteCode.tells
    rw [here]
    exact List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨stands, List.any_eq_true.mpr
      ⟨r, region, List.isPrefixOf_iff_prefix.mpr (above.trans within)⟩⟩, listed⟩
  unfold SiteCode.tells at told
  cases launch : code.launching? q with
  | none =>
    rw [launch] at told
    dsimp only at told
    split at told
    · rename_i stands
      exact lift q.pos (List.contains_iff_mem.mp stands) low told
    · cases told
  | some τ =>
    rw [launch] at told
    obtain ⟨p, taken, listed⟩ := List.mem_flatMap.mp told
    obtain ⟨stands, some_⟩ := List.mem_filter.mp taken
    obtain ⟨r, region, above⟩ := List.any_eq_true.mp some_
    refine lift p stands (List.IsPrefix.trans ?_ (List.isPrefixOf_iff_prefix.mp above)) listed
    unfold SiteCode.launching? at launch
    cases found : code.siteAt q with
    | some υ =>
      rw [found] at launch
      cases launch
      have first := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at first
      cases form : τ.form with
      | run =>
        simp only [SourceSite.regions, form] at region
        exact pre.trans (run_under found good form inside region)
      | loop | certified =>
        simp only [SourceSite.regions, form, List.mem_singleton] at region
        rw [region, first.1.2]
        exact low
    | none =>
      rw [found] at launch
      simp only [Option.none_or] at launch
      split at launch
      · have first := List.find?_some launch
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at first
        cases form : τ.form with
        | run => exact absurd form first.1.2
        | loop | certified =>
          simp only [SourceSite.regions, form, List.mem_singleton] at region
          rw [region, first.2]
          exact low
      · cases launch

#print axioms Inputs.standing
#print axioms Aligned.inner_row
#print axioms tells_within

end Kernel.CalleeRows
