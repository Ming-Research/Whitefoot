module

public import Whitefoot.InnerRows
public import Whitefoot.JoinArrival
public import Whitefoot.MarkWrites
public import Whitefoot.CallProof.MemberLayer

/-! # What the enclosing member executes below an inner site's member (#2409)

From the launch of a site inside member `y` to its join, each strand that runs
below a member `z` of the site executes, of `y`'s own statements, the launch's or
one in `z`'s region (`statements_within`). What the reading tells of such a
statement it tells at the launch (`StandsWithin.told`), and the reading of `y` is the
same at both (`ctx_kept`).

Nothing here formalizes a sentence of the specification: it is proof machinery for
the statements of `StatementCover.lean`.
-/

@[expose] public section


namespace Kernel.CallProof

open CalleeRows (Under Aligned)

variable {c : Started SiteCode} {ty : SourceTyping} {env : Env} {ms : Nat → Machine SourcePt} {p t j : Nat}
  {m m₁ : Machine SourcePt} {s y z u : StrandId} {x st : Strand SourcePt} {f g : Frame SourcePt}
  {es : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt} {ids : List StrandId}
  {key : MemberKey} {now : ExecutingStatements} {w₀ : MemberAt} {pt q : SourcePt}

/-! ## A statement in the region of an inner member -/

/-- `q` is the launch's point, or a point in the region of the member `w₀`. -/
def StandsWithin (code : SiteCode) (pt : SourcePt) (w₀ : MemberAt) (q : SourcePt) : Prop :=
  q = pt ∨ (code.Good q ∧ Under q ∧ ∃ w, q.inside = some w ∧ w₀.region <+: w.region)

theorem StandsWithin.told {code : SiteCode} {σ : SourceSite} (site : code.siteAt pt = some σ)
    (mem : ∃ r ∈ σ.regions, r <+: w₀.region) (h : StandsWithin code pt w₀ q) (ctx : MemberCtx) {a : FootAccess SitePlace} (told : a ∈ code.tells ctx q) :
    a ∈ code.tells ctx pt := by
  rcases h with rfl | ⟨good, at_, w, inside, pre⟩
  · exact told
  · exact CalleeRows.tells_within site good at_ inside mem pre ctx told

/-- A member stands at or below a position of its site: the body of a loop is below
the loop's. -/
theorem solo_region {σ : SourceSite} {sm : SoloMember} (mem : sm ∈ σ.solo) : ∃ r ∈ σ.regions, r <+: sm.region := by
  unfold SourceSite.solo at mem
  unfold SourceSite.regions
  cases form : σ.form with
  | run =>
    rw [form] at mem
    have mem : sm ∈ σ.positions.map (SoloMember.statement σ.first) := mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact ⟨p, hp, List.prefix_refl p⟩
  | loop | certified =>
    rw [form] at mem
    have mem : sm ∈ [SoloMember.iteration σ.first] := mem
    rw [List.mem_singleton.mp mem]
    exact ⟨σ.first, List.mem_singleton.mpr rfl, List.prefix_append _ _⟩

/-- The frame of an inner member's first activation stands in one region of its
site, at every machine after the launch. A member of a site inside another is no
call (`CalleeRows.Roles`). -/
theorem inner_entry (i : CalleeRows.Inputs c ty) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g es cells next z key) (inner : g.point.inside ≠ none) :
    ∃ σ w₀, c.code.siteAt g.point = some σ ∧ (∃ r ∈ σ.regions, r <+: w₀.region) ∧
      ∀ n, j < n → n ≤ p → ∀ u v, (ms n).strand? u = some v → ∀ h ∈ v.frames, h.act = (z, 0) →
        h.point.inside = some w₀ := by
  have lt := L.begins.lt
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨b, _, starts, _, before, _⟩ := L.occurs run lt (Nat.le_refl p)
  have fresh : (z, key) ∉ (ms j).members := by
    rw [← before]
    exact starts.2.2.2.2.2.1
  have step : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) := L.begins.begins.step
  obtain ⟨e, child, entry, born, running, frames⟩ := taken_entry reach L.site step L.begins.listed fresh L.begins.taken
  obtain ⟨look, _, _, ⟨callers, top⟩, store, evs, row⟩ := L.site
  obtain ⟨σ, site, _, _, finish⟩ := SiteCode.launch_row (c := c.code) row
  have good := (i.standing reach look (f := g) (by rw [top]; exact List.mem_cons_self)).1
  obtain ⟨_, roles⟩ := i.rows good row
  rcases roles with never | ⟨_, _, _, eq, _, each⟩
  · exact never.elim
  injection eq with one _ _
  rw [← one] at each
  obtain ⟨⟨fn, pos, wraps⟩, _, _, calls⟩ := each e (List.mem_of_getElem? entry)
  have uncalled : e.1.callAct? = none := by
    cases called : e.1.callAct? with
    | none => rfl
    | some a => exact absurd (DescribeProof.MemberStacks.outside_of_free (calls a called)) inner
  cases inside : e.1.inside with
  | none =>
    rw [DescribeProof.MemberStacks.memberOf_uncalled uncalled, inside] at wraps
    simp at wraps
  | some w₀ =>
    have siteRowAt : (Code.rowAt c.code g.point g.act : Row SourcePt) =
        siteRow c.code.base.params c.code.base.source σ g.point g.act := by
      show c.code.rowAt g.point g.act = _
      simp only [SiteCode.rowAt, site]
    obtain ⟨sm, index, at_, _⟩ := launch_member site (siteRowAt.symm.trans finish) entry inside
    refine ⟨σ, w₀, site, at_ ▸ solo_region (List.mem_of_getElem? index), fun n low high u v there h mem own => ?_⟩
    exact (entry_inside i (reach.tail step) (run.reaches low high) L.begins.listed born running frames there mem own).trans
      inside

/-! ## The rows below it -/

theorem own_row_head (h : m.ownRow? y s = some q) :
    ∃ x v fs, m.strand? s = some x ∧ x.frames = v :: fs ∧ m.rowOf y s (y, 0) v = true ∧ v.point = q := by
  unfold Machine.ownRow? at h
  obtain ⟨v, head, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i row
    simp only [rowFrame?] at head
    obtain ⟨x, look, head⟩ := Option.bind_eq_some_iff.mp head
    split at head
    · obtain ⟨fs, frames⟩ := List.head?_eq_some_iff.mp head
      exact ⟨x, v, fs, look, frames, row, Option.some.inj h⟩
    · cases head
  · cases h

/-- What is known of the frames of `z`'s first activation at a machine. -/
def BasedAt (m : Machine SourcePt) (z : StrandId) (w₀ : MemberAt) : Prop :=
  ∀ u v, m.strand? u = some v → ∀ h ∈ v.frames, h.act = (z, 0) → h.point.inside = some w₀

theorem row_inside (i : CalleeRows.Inputs c ty) (reach : Reaches c env (Machine.start c) m) (pre : y <+: z) (ne : y ≠ z)
    (under : z <+: s) (based : BasedAt m z w₀) (h : m.ownRow? y s = some q) : StandsWithin c.code pt w₀ q := by
  obtain ⟨x, v, fs, look, frames, row, rfl⟩ := own_row_head h
  have mem : v ∈ x.frames := by
    rw [frames]
    exact List.mem_cons_self
  have live : x.completed = false := by
    cases done : x.completed with
    | false => rfl
    | true =>
      have none_ := (StrandOrigins.everyone reach _ _ look).done done
      simp [StrandOrigins.heldOf, frames] at none_
  obtain ⟨good, at_⟩ := i.standing reach look mem
  have owner := StrandOrigins.frameOwner reach look mem
  obtain ⟨w, inside, region⟩ := (aligned_reached i reach).inner_row reach look live frames row pre ne
    (under.trans owner.under) (w₀ := w₀) fun h there own => by
      obtain ⟨u, v, found, here⟩ := CalleeRows.line_frame there
      exact based u v found h here own
  exact .inr ⟨good, at_, w, inside, region⟩

/-- Each strand at or below `z` executes the launch's statement, or one in the
region of `w₀`. -/
def BelowWithin (code : SiteCode) (pt : SourcePt) (w₀ : MemberAt) (z : StrandId) (m : Machine SourcePt)
    (now : ExecutingStatements) : Prop :=
  ∀ u, Lineage.Present m u → z <+: u → ∀ q, now u = some q → StandsWithin code pt w₀ q

theorem BelowWithin.executes (i : CalleeRows.Inputs c ty) (reach : Reaches c env (Machine.start c) m) (pre : y <+: z)
    (ne : y ≠ z) (based : BasedAt m z w₀) (held : BelowWithin c.code pt w₀ z m now) (there : Lineage.Present m u)
    (under : z <+: u) (here : now.next y m u = some q) : StandsWithin c.code pt w₀ q := by
  unfold ExecutingStatements.next at here
  cases row : m.ownRow? y u with
  | some v =>
    rw [row] at here
    have here : some v = some q := here
    rw [Option.some.inj here] at row
    exact row_inside i reach pre ne under based row
  | none =>
    rw [row] at here
    exact held u there under q here

/-- Just after the launch every strand below `z` executes the launch. -/
theorem first_within (i : CalleeRows.Inputs c ty) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g es cells next z key) (starter : st.id = s) (frames : st.frames = x.frames)
    (mode : x.mode = .joining ids cells next) (some_ : cells ≠ []) (look : (ms (j + 1)).strand? s = some x)
    (under : y <+: g.origin) (away : ¬ y <+: g.readAct.1) :
    ∃ now, ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) (ms (j + 1)) now ∧
      BelowWithin c.code g.point w₀ z (ms (j + 1)) now := by
  have le := Nat.le_of_lt L.begins.lt
  have past := run.started le
  obtain ⟨now, path⟩ := trackStatements (run.before le) y
  have step : stepBy c env (ms j) st.id = some (ms (j + 1)) := L.begins.begins.step
  have path' := FollowedRuns.step st.id path trivial step
  obtain ⟨f, fs, _, _, _, _, top, _, stands⟩ := launch_held i path' s x ids cells next look mode some_
  obtain ⟨_, _, _, ⟨callers, top'⟩, _⟩ := L.site
  have same : f = g := (List.cons.inj (top.symm.trans (frames.symm.trans top'))).1
  rw [same] at stands
  have at_ := stands under away
  refine ⟨_, path', fun u there sub q here => .inl ?_⟩
  have absent : ((ms j).strand? u).isNone = true := by
    cases get : (ms j).strand? u with
    | none => rfl
    | some w =>
      have used := (FrameStep.inv_reaches past (FrameStep.inv_start c)).ids w (List.mem_of_find?_eq_some get)
      rw [Lineage.foundId get] at used
      have sub := sub
      rw [L.id] at sub
      exact absurd (used _ _ sub) (Nat.not_lt.mpr (Nat.le_add_right _ _))
  unfold stillExecuting at at_ here
  rw [ite_eq_left (show s = st.id ∨ ((ms j).strand? s).isNone = true from .inl starter.symm)] at at_
  rw [ite_eq_left (show u = st.id ∨ ((ms j).strand? u).isNone = true from .inr absent)] at here
  exact Option.some.inj (here.symm.trans at_)

/-- From the launch to the join, each strand below the member `z` executes the
launch's statement of the enclosing member, or one in `z`'s region. -/
theorem statements_within (i : CalleeRows.Inputs c ty) (run : RunTo c env ms p)
    (steps : Lineage.Preserves c env (ms p)) (le : t ≤ p) (live : (ms t).ended = none)
    (L : MemberLaunch c env ms p j st g es cells next z key) (before : j < t) (mode : x.mode = .joining ids cells next)
    (mem : z ∈ ids) (still : ∀ i, j < i → i ≤ t → (ms i).strand? s = some x) (some_ : cells ≠ [])
    (starter : st.id = s) (frames : st.frames = x.frames) (pre : y <+: z) (ne : y ≠ z) (under : y <+: g.origin)
    (away : ¬ y <+: g.readAct.1) (based : ∀ n, j < n → n ≤ p → BasedAt (ms n) z w₀) :
    ∀ n, j < n → n ≤ t → ∃ now, ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) (ms n) now ∧
      BelowWithin c.code g.point w₀ z (ms n) now := by
  intro n
  induction n with
  | zero => exact fun low => absurd low (Nat.not_lt_zero _)
  | succ n ih =>
    intro low high
    rcases Nat.lt_or_ge j n with less | more
    · obtain ⟨now, path, held⟩ := ih less (Nat.le_of_lt high)
      have top : n < p := Nat.lt_of_lt_of_le high le
      obtain ⟨b, src, h⟩ := joined_interval run steps le live L mode mem still less high
      have here : Lineage.Present (ms n) z :=
        strand_stays (run.started L.begins.lt) (run.reaches less (Nat.le_of_lt top)) L.child
      have inv := FrameStep.inv_reaches h.before (FrameStep.inv_start c)
      cases src with
      | strand u =>
        have step : stepBy c env (ms n) u = some (ms (n + 1)) := h.step
        refine ⟨_, .step u path trivial step, fun v there sub q at_ => ?_⟩
        rcases StrandOrigins.moved inv (StrandOrigins.everyone h.before) h.step with never | ⟨X, Y, get, moved⟩
        · cases never
        have get : (ms n).strand? u = some X := get
        unfold stillExecuting at at_
        split at at_
        · rename_i which
          have below : z <+: u := by
            by_cases same : v = u
            · exact same ▸ sub
            have absent := which.resolve_left same
            obtain ⟨w, found⟩ := there
            rcases moved.others v w same found with old | ⟨_, d, _, eq⟩
            · rw [old] at absent
              cases absent
            · rw [eq] at sub
              rcases List.prefix_concat_iff.mp sub with whole | short
              · obtain ⟨w, found⟩ := here
                rw [← whole.trans eq.symm, found] at absent
                cases absent
              · exact (MemberBeside.ownerOf h.before get).longest z here short
          exact held.executes i h.before pre ne (based n less (Nat.le_of_lt top)) ⟨X, get⟩ below at_
        · rename_i which
          cases found : (ms n).strand? v with
          | none => exact absurd (.inr (by rw [found]; rfl)) which
          | some w => exact held v ⟨w, found⟩ sub q at_
      | host u =>
        refine ⟨now, .host (.host u) path (by simp) h.step, fun v there sub q at_ => held v ?_ sub q at_⟩
        have same := OwnStep.host_ids (fun _ e => by cases e) h.step
        have there := StrandOrigins.present_ids.mp there
        rw [same] at there
        exact StrandOrigins.present_ids.mpr there
      | terminate =>
        refine ⟨now, .host .terminate path (by simp) h.step, fun v there sub q at_ => held v ?_ sub q at_⟩
        have same := OwnStep.host_ids (fun _ e => by cases e) h.step
        have there := StrandOrigins.present_ids.mp there
        rw [same] at there
        exact StrandOrigins.present_ids.mpr there
    · rw [Nat.le_antisymm more (Nat.le_of_lt_succ low)]
      exact first_within i run L starter frames mode some_ (still (j + 1) (Nat.lt_succ_self j) before) under away

/-! ## The reading of the enclosing member stays -/

/-- What holds of a strand's frames holds of what it goes on in. -/
theorem inside_facing (ok : Aligned m.members c m) {v : Strand SourcePt} (look : m.strand? u = some v) {act : ActId}
    {k : Option MemberAt} (all : ∀ h ∈ v.frames, h.act = act → h.point.inside = k) :
    Facing (fun p : SourcePt => p.inside = k) act v.facing := by
  obtain ⟨_, _, _, goes, _⟩ := ok u v look
  unfold Strand.facing
  cases mode : v.mode with
  | run => exact all
  | joining _ _ next | host _ _ _ next _ | atomic _ _ _ next =>
    rw [mode] at goes
    cases frames : v.frames with
    | nil =>
      show Facing (fun p : SourcePt => p.inside = k) act []
      intro _ mem _
      cases mem
    | cons h rest =>
      rw [frames] at all
      show Facing (fun p : SourcePt => p.inside = k) act ({ h with point := next } :: rest)
      intro w mem own
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (goes.2 _ _ frames).2.trans (all h List.mem_cons_self own)
      · exact all w (List.mem_cons_of_mem _ mem) own

/-- The reading of a member that stands in another's region at the later of two
machines is the same at both. -/
theorem ctx_kept (i : CalleeRows.Inputs c ty) (reach : Reaches c env (Machine.start c) m₁) (path : Reaches c env m₁ m)
    {v : Frame SourcePt} (mem : v ∈ CalleeRows.lineOf m s) (act : v.act = (y, 0)) (inside : v.point.inside = some w₀)
    {ctx : MemberCtx} (old : c.code.ctxOf? m₁ y = some ctx) : c.code.ctxOf? m y = some ctx := by
  have whole := Lineage.append reach path
  unfold SiteCode.ctxOf? at old
  obtain ⟨b, base, old⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨r, hr, hit⟩ : ∃ r ∈ m₁.strands, r.frames.find? (·.act == (y, 0)) = some b :=
    List.exists_of_findSome?_eq_some base
  have found : m₁.strand? r.id = some r := strand?_of_nodup (FrameReach.struct_reaches reach).nd hr
  have here : b ∈ r.frames := List.mem_of_find?_eq_some hit
  have own : b.act = (y, 0) := beq_iff_eq.mp (List.find?_some (p := fun v : Frame SourcePt => v.act == (y, 0)) hit)
  have alloc : FrameStep.Allocated m₁ (y, 0) := by
    rw [← own]
    exact (FrameStep.inv_reaches reach (FrameStep.inv_start c)).acts _ (StrandOrigins.frameLive reach found here)
  have before : ∀ r ∈ m₁.strands, Facing (fun p : SourcePt => p.inside = b.point.inside) (y, 0) r.facing := by
    intro r hr
    have found : m₁.strand? r.id = some r := strand?_of_nodup (FrameReach.struct_reaches reach).nd hr
    refine inside_facing (aligned_reached i reach) found fun h there at_ => ?_
    have line : h ∈ CalleeRows.lineOf m₁ r.id := by
      show h ∈ m₁.frameLine (m₁.strands.length + 1) r.id
      simp only [Machine.frameLine, found]
      exact List.mem_append_left _ there
    rw [Option.some.inj ((CalleeRows.base_frame reach line at_).symm.trans base)]
  obtain ⟨u, r, there, mem'⟩ := CalleeRows.line_frame mem
  have same := facing_inside (aligned_reached i whole) there
    (inside_kept i reach path alloc before r (List.mem_of_find?_eq_some there)) mem' act
  have eq : b.point.inside = some w₀ := same.symm.trans inside
  simp only [eq] at old
  unfold SiteCode.ctxOf?
  rw [CalleeRows.base_frame whole mem act]
  simp only [Option.bind_some, inside]
  exact old

#print axioms statements_within
#print axioms ctx_kept

end Kernel.CallProof
