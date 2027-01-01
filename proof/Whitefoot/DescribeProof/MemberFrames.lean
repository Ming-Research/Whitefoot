module

public import Whitefoot.DescribeProof.StrandStacks
public import Whitefoot.MemberView
public import Whitefoot.DescribeProof.SiteRows

/-!
# The stack of a strand that ran the members of any site in order (part L8)

A member of an overlap site runs above what follows it: a run's member above
the entry of the next, an iteration of a counted loop above the next iteration,
and the last of either above the frame that reached the site, at the point the
site goes on at (`AfterMember`). So the end of a member leads to the next member's
statement, or on from the site, in the activation whose statement the site is,
which waits below on the same stack (`memberFrames_reached`).

It holds of every member at any point it has come to, of the calls and of the
others, and of the sites inside a member. It takes of the code that it is an
accepted source's whose sites are formed, and nothing of what the program's
bodies realize.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

/-- The member a point is of: its function, the statement or the loop's body
it is, and the activation whose statement its site is. -/
def SourcePt.memberOf (pt : SourcePt) : Option (String × SPos × ActId) :=
  match pt.callAct? with
  | some act => some (pt.fn, pt.pos, act)
  | none => pt.inside.map fun w => (w.fn, w.region, w.base)

/-- Frame `f` stands where control goes when a member ends that is the statement
or the loop's body at `p` of the function `fn`, `base` being the activation
whose statement its site is.

- `next`: the member is a run's, and `f` is the next one's, at its statement.
- `leave`: the member is a run's last, and `f` is the frame that reached the
  site, at the point the statement's normal edge continues at. Where that edge
  ends a scope and the member is no call, `f` takes the edge itself, at
  `runLeavePhase`.
- `iterate`: the member is an iteration, and `f` is the next one's, where the
  loop enters its body.
- `finish`: the member is a loop's last iteration, and `f` is the frame that
  reached the loop, at the point after its iterations. -/
inductive AfterMember (c : SiteCode) (fn : String) (p : SPos) (base : ActId) (f : Frame SourcePt) : Prop
  | next (s : SourceSite) (before after : List SPos) (q : SPos) :
      s ∈ c.sites → s.form = .run → s.fn = fn → s.positions = before ++ p :: q :: after →
      f.point.memberOf = some (fn, q, base) → f.point.fn = fn ∧ f.point.pos = q ∧ f.point.phase = 0 →
      AfterMember c fn p base f
  | leave (s : SourceSite) (g : SourceFn) (target : Arrival) :
      s ∈ c.sites → s.form = .run → s.fn = fn → s.positions.getLast? = some p → c.base.source.fn? fn = some g →
      followingWith g.body p = some target → f.readAct = base →
      f.point = backTo f.point.inside
        { fn, pos := (stmtContinuation posInfo g p target).1.1,
          phase := if (stmtContinuation posInfo g p target).1 == (p, 1) &&
              !(posInfo g p).any fun pi => callStatement c.base.params c.base.source pi.stmt
            then runLeavePhase else (stmtContinuation posInfo g p target).1.2 } →
      AfterMember c fn p base f
  | iterate (s : SourceSite) (g : SourceFn) (first : Arrival) :
      s ∈ c.sites → s.form ≠ .run → s.fn = fn → p = s.first ++ [0] → c.base.source.fn? fn = some g →
      enterWith g.body s.first 0 = some first → f.point.memberOf = some (fn, p, base) →
      f.point = backTo f.point.inside { fn, pos := first.1.1, phase := first.1.2 } →
      AfterMember c fn p base f
  | finish (s : SourceSite) :
      s ∈ c.sites → s.form ≠ .run → s.fn = fn → p = s.first ++ [0] → f.readAct = base →
      f.point = backTo f.point.inside { fn, pos := s.first, phase := loopLaunchPhase } →
      AfterMember c fn p base f

namespace DescribeProof

namespace MemberStacks

open RowReasons SourceJoins

variable {c : SiteCode}

/-! ## The member a point is of -/

theorem memberOf_uncalled {pt : SourcePt} (none_ : pt.callAct? = none) :
    pt.memberOf = pt.inside.map fun w => (w.fn, w.region, w.base) := by
  simp only [SourcePt.memberOf, none_]

theorem memberOf_plain {pt : SourcePt} (plain : pt.caller = none) : pt.memberOf = none := by
  simp only [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, plain, Option.map_none]

theorem memberOf_bare {pt : SourcePt} (bare : Bare c pt) : pt.memberOf = none := by
  rcases bare with plain | ⟨range, refs, role, _⟩
  · exact memberOf_plain plain
  · simp only [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, role, Option.map_none]

/-- A row of a member goes on in it. -/
theorem next_inside (w : MemberAt) (q : SourcePt) : (w.next q).inside = some w := by
  unfold MemberAt.next
  split
  · split <;> rfl
  · rfl

theorem memberOf_next (w : MemberAt) (q : SourcePt) : (w.next q).memberOf = some (w.fn, w.region, w.base) := by
  rw [memberOf_uncalled (w.next_called q), next_inside]
  rfl

/-- A starter goes on in the member its site stands in, or in none. -/
theorem back_inside (inside : Option MemberAt) {q : SourcePt} (plain : q.caller = none) :
    (backTo inside q).inside = inside ∧ (backTo inside q).callAct? = none := by
  cases inside with
  | none => simp only [backTo, SourcePt.inside, SourcePt.callAct?, plain, and_self]
  | some w => exact ⟨next_inside w q, w.next_called q⟩

/-- The activation a frame is read in is its own outside any member, and at a
member's point the one whose statement the member's site is. -/
theorem readAct_of_none {f : Frame SourcePt} (none_ : f.point.memberOf = none) : f.readAct = f.act := by
  show (f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act)) = f.act
  cases called : f.point.callAct? with
  | some _ => simp only [SourcePt.memberOf, called] at none_; cases none_
  | none =>
    rw [memberOf_uncalled called] at none_
    simp only [Option.map_eq_none_iff.mp none_, Option.map_none, Option.getD_none]

theorem readAct_of_some {f : Frame SourcePt} {fn : String} {p : SPos} {base : ActId}
    (some_ : f.point.memberOf = some (fn, p, base)) : f.readAct = base := by
  show (f.point.callAct?.getD ((f.point.inside.map (·.base)).getD f.act)) = base
  cases called : f.point.callAct? with
  | some a =>
    simp only [SourcePt.memberOf, called, Option.some.injEq, Prod.mk.injEq] at some_
    exact some_.2.2
  | none =>
    rw [memberOf_uncalled called] at some_
    obtain ⟨w, inside, eq⟩ := Option.map_eq_some_iff.mp some_
    simp only [Prod.mk.injEq] at eq
    simp only [inside, Option.map_some, Option.getD_some, Option.getD_none]
    exact eq.2.2

theorem free_parts {pt : SourcePt} (none_ : pt.memberOf = none) : pt.callAct? = none ∧ pt.inside = none := by
  cases called : pt.callAct? with
  | some _ => simp only [SourcePt.memberOf, called] at none_; cases none_
  | none =>
    rw [memberOf_uncalled called] at none_
    exact ⟨rfl, Option.map_eq_none_iff.mp none_⟩

/-- Point `q` is of the member point `p` is of, with the same table of names,
or both are of none. -/
def SameMember (p q : SourcePt) : Prop :=
  q.memberOf = p.memberOf ∧ q.callAct? = p.callAct? ∧ q.inside = p.inside

theorem sameMember_free {p q : SourcePt} (hp : p.memberOf = none) (hq : q.memberOf = none) : SameMember p q :=
  ⟨hq.trans hp.symm, (free_parts hq).1.trans (free_parts hp).1.symm, (free_parts hq).2.trans (free_parts hp).2.symm⟩

theorem leads_mono {F F' G G' : SourcePt → Prop} (hF : ∀ q, F q → F' q) (hG : ∀ q, G q → G' q)
    {ctl : Control SourcePt} (h : ctl.Leads F G) : ctl.Leads F' G' := by
  cases ctl <;> first
    | exact hG _ h
    | exact hF _ h
    | exact ⟨hF _ h.1, hG _ h.2⟩
    | exact ⟨h.1, hG _ h.2⟩
    | exact h

/-! ## The condition on a stack -/

/-- Below the frame of a member stands what follows the member. -/
def Linked (c : SiteCode) (g : Frame SourcePt) (below : List (Frame SourcePt)) : Prop :=
  ∀ fn p base, g.point.memberOf = some (fn, p, base) → ∃ f rest, below = f :: rest ∧ AfterMember c fn p base f

theorem linked_free {q : SourcePt} (none_ : q.memberOf = none) : BeginsAny (Linked c) q := by
  intro g below point fn p base some_
  rw [point, none_] at some_
  cases some_

/-- A frame that goes on in the same member, or in none, has what it had below
it. -/
theorem linked_on {f : Frame SourcePt} {callers : List (Frame SourcePt)} (h : Linked c f callers) {q : SourcePt}
    (same : q.memberOf = f.point.memberOf) : ResumesOn (Linked c) (f :: callers) q := by
  intro f' callers' eq g _ point fn p base some_
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  rw [point, same] at some_
  exact h fn p base some_

/-- The activation whose statement a member's site is waits below it. -/
theorem linked_base : ∀ {below : List (Frame SourcePt)} {g : Frame SourcePt} {fn : String} {p : SPos} {base : ActId},
    Stacked (Linked c) (g :: below) → g.point.memberOf = some (fn, p, base) → ∃ h ∈ below, h.act = base
  | [], g, fn, p, base, stack, some_ => by
    obtain ⟨_, _, eq, _⟩ := stack.1 fn p base some_
    cases eq
  | f :: rest, g, fn, p, base, stack, some_ => by
    obtain ⟨f', rest', eq, follows⟩ := stack.1 fn p base some_
    cases eq
    have deeper : ∀ {fn' : String} {p' : SPos}, f.point.memberOf = some (fn', p', base) →
        ∃ h ∈ f :: rest, h.act = base := fun some_ => by
      obtain ⟨h, hh, eq⟩ := linked_base stack.2 some_
      exact ⟨h, List.mem_cons_of_mem _ hh, eq⟩
    have starts : f.readAct = base → ∃ h ∈ f :: rest, h.act = base := fun reads => by
      cases of : f.point.memberOf with
      | none => exact ⟨f, List.mem_cons_self, (readAct_of_none of).symm.trans reads⟩
      | some x =>
        obtain ⟨fn', p', base'⟩ := x
        obtain rfl : base' = base := (readAct_of_some of).symm.trans reads
        exact deeper of
    cases follows with
    | next _ _ _ _ _ _ _ _ of _ => exact deeper of
    | leave _ _ _ _ _ _ _ _ _ reads _ => exact starts reads
    | iterate _ _ _ _ _ _ _ _ _ of _ => exact deeper of
    | finish _ _ _ _ _ reads _ => exact starts reads

/-- A member inherits its base and its two name tables from a frame
below all the siblings that were installed with it. -/
structure Parent (w : MemberAt) (inside : Option MemberAt) (a : ActId) : Prop where
  base : w.base = reaching inside a
  outer : ∃ ns, w.outer = outerNames inside a ns
  seen : ∃ ns, w.seen = seenNames inside a ns

def Tracked (c : SiteCode) (f : Frame SourcePt) (below : List (Frame SourcePt)) : Prop :=
  Linked c f below ∧ ∀ w, f.point.inside = some w →
    ∃ g ∈ below, g.point.callAct? = none ∧ Parent w g.point.inside g.act

theorem Tracked.links : ∀ {fs}, Stacked (Tracked c) fs → Stacked (Linked c) fs
  | [], _ => trivial
  | _ :: _, h => ⟨h.1.1, Tracked.links h.2⟩

private theorem tracked_free {q : SourcePt} (none_ : q.memberOf = none) : BeginsAny (Tracked c) q := by
  intro g below point
  refine ⟨linked_free none_ g below point, fun w h => ?_⟩
  rw [point] at h
  cases called : q.callAct? <;> simp [SourcePt.memberOf, called, h] at none_

private theorem tracked_on {f : Frame SourcePt} {callers : List (Frame SourcePt)} (h : Tracked c f callers)
    {q : SourcePt} (same : q.memberOf = f.point.memberOf) (inside : q.inside = f.point.inside) :
    ResumesOn (Tracked c) (f :: callers) q := by
  intro f' callers' eq g act point
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  exact ⟨linked_on h.1 same _ _ rfl g act point, fun w hw => h.2 w (by rwa [point, inside] at hw)⟩

/-! ## A launch -/

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A member of a run begins at its statement. -/
theorem member_begins {prm : RowParams} {src : Source} {s : SourceSite} {f : SourceFn}
    {inside : Option MemberAt} {act : ActId} {refs : List (String × Held)} {p : SPos}
    {e : SourcePt × List (String × Held)} (h : siteMember prm src s f inside act refs p = .ok e) :
    e.1.memberOf = some (s.fn, p, reaching inside act) ∧ e.1.fn = s.fn ∧ e.1.pos = p ∧ e.1.phase = 0 := by
  unfold siteMember at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i shape
          cases h
          have outside : inside = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp shape).1
          subst outside
          exact ⟨rfl, rfl, rfl, rfl⟩
        · cases h
          refine ⟨memberOf_next _ _, ?_⟩
          have within : (runMember s.fn f inside act p ‹PosInfo› (refs.map (·.1))).region.isPrefixOf p = true :=
            List.isPrefixOf_iff_prefix.mpr (List.prefix_refl p)
          have here : (runMember s.fn f inside act p ‹PosInfo› (refs.map (·.1))).next { fn := s.fn, pos := p } =
              { fn := s.fn, pos := p,
                caller := some (.member (runMember s.fn f inside act p ‹PosInfo› (refs.map (·.1)))) } := by
            unfold MemberAt.next
            exact ite_eq_left within
          rw [here]
          exact ⟨rfl, rfl, rfl⟩

/-- The members of a run stand above the frame that reached it. -/
private theorem run_stack {s : SourceSite} (hs : s ∈ c.sites) (form : s.form = .run) {base : ActId}
    {x : Frame SourcePt} {callers : List (Frame SourcePt)}
    (leaves : ∀ p, s.positions.getLast? = some p → AfterMember c s.fn p base x)
    (stack : Stacked (Tracked c) (x :: callers))
    {F : SPos → Except String (SourcePt × List (String × Held))}
    (each : ∀ p e, F p = .ok e → e.1.memberOf = some (s.fn, p, base) ∧ e.1.fn = s.fn ∧ e.1.pos = p ∧ e.1.phase = 0)
    (parent : ∀ p e, F p = .ok e → ∀ w, e.1.inside = some w → x.point.callAct? = none ∧ Parent w x.point.inside x.act)
    (o : StrandId) :
    ∀ (ps before : List SPos) (es : List (SourcePt × List (String × Held))) (d : Nat),
      s.positions = before ++ ps → ps.mapM F = .ok es →
      Stacked (Tracked c) (ReplayEffects.orderedFrames o d es ++ x :: callers)
  | [], _, es, _, _, ok => by
    rw [List.mapM_nil] at ok
    cases ok
    exact stack
  | p :: ps, before, es, d, split_, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨e, he, ok⟩ := bind_ok ok
    obtain ⟨rest, more, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨entry, args⟩ := e
    refine ⟨⟨fun fn q b some_ => ?_, ?parent⟩, run_stack hs form leaves stack each parent o ps (before ++ [p]) rest (d + 1)
      (by simp [split_]) more⟩
    case parent =>
      intro w hw
      exact ⟨x, List.mem_append_right _ List.mem_cons_self, parent p _ he w hw⟩
    have here := (each p _ he).1.symm.trans some_
    simp only [Option.some.injEq, Prod.mk.injEq] at here
    obtain ⟨rfl, rfl, rfl⟩ := here
    cases ps with
    | nil =>
      rw [List.mapM_nil] at more
      cases more
      exact ⟨x, callers, rfl, leaves p (by simp [split_])⟩
    | cons q ps =>
      rw [List.mapM_cons] at more
      obtain ⟨e', he', more⟩ := bind_ok more
      obtain ⟨rest', _, more⟩ := bind_ok more
      cases more
      obtain ⟨entry', args'⟩ := e'
      obtain ⟨of, begins⟩ := each q _ he'
      exact ⟨_, _, rfl, .next s before ps q hs form rfl split_ of begins⟩

/-- The iterations of a counted loop stand above the frame that reached it. -/
private theorem loop_stack {fn : String} {p : SPos} {base : ActId} {x : Frame SourcePt}
    {callers : List (Frame SourcePt)} (ends : AfterMember c fn p base x) (stack : Stacked (Tracked c) (x :: callers))
    {entry : SourcePt} (of : entry.memberOf = some (fn, p, base))
    (parent : ∀ w, entry.inside = some w → x.point.callAct? = none ∧ Parent w x.point.inside x.act)
    (iterates : ∀ f : Frame SourcePt, f.point = entry → AfterMember c fn p base f) (o : StrandId) :
    ∀ (es : List (SourcePt × List (String × Held))) (d : Nat), (∀ e ∈ es, e.1 = entry) →
      Stacked (Tracked c) (ReplayEffects.orderedFrames o d es ++ x :: callers)
  | [], _, _ => stack
  | (e, args) :: es, d, all => by
    refine ⟨⟨fun fn' p' base' some_ => ?_, ?parent⟩, loop_stack ends stack of parent iterates o es (d + 1)
      fun e he => all e (List.mem_cons_of_mem _ he)⟩
    case parent =>
      intro w hw
      have h : e = entry := all _ List.mem_cons_self
      exact ⟨x, List.mem_append_right _ List.mem_cons_self, parent w (h ▸ (show e.inside = some w from hw))⟩
    have here : e = entry := all _ List.mem_cons_self
    have some_ : e.memberOf = some (fn', p', base') := some_
    rw [here, of] at some_
    simp only [Option.some.injEq, Prod.mk.injEq] at some_
    obtain ⟨rfl, rfl, rfl⟩ := some_
    cases es with
    | nil => exact ⟨x, callers, rfl, ends⟩
    | cons e' es =>
      obtain ⟨e', args'⟩ := e'
      exact ⟨_, _, rfl, iterates { point := e', act := (o ++ [d + 1], 0), origin := o ++ [d + 1] }
        (all _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- What a row that launches a site does to a stack `Tracked` speaks of. -/
def LaunchKeeps (c : SiteCode) (f : Frame SourcePt) (ctl : Control SourcePt) : Prop :=
  ∀ callers, Tracked c f callers →
    ctl.Leads (BeginsAny (Tracked c)) (ResumesOn (Tracked c) (f :: callers)) ∨
      ∃ ms cells next, ctl = .overlap ms cells next ∧ ResumesOn (Tracked c) (f :: callers) next ∧
        ∀ d g, g.act = f.act → g.point = next → Stacked (Tracked c) callers →
          Stacked (Tracked c) (ReplayEffects.orderedFrames f.origin d ms ++ g :: callers)

private theorem launch_keeps {s : SourceSite} {f : Frame SourcePt} (site : c.siteAt f.point = some s) :
    RowFinishes (LaunchKeeps c f) (siteRow c.base.params c.base.source s f.point f.act) := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have uncalled : f.point.callAct? = none := by
    cases called : f.point.callAct? with
    | none => rfl
    | some a =>
      obtain ⟨⟨fn, pos, phase, who⟩, act, dests, origin⟩ := f
      have role : who = some (.call a) := called_role called
      subst role
      have none_ := SiteCode.no_launch c fn pos phase a
      rw [none_] at site
      cases site
  -- The frame that reached the site goes on in the member it stood in.
  have back : ∀ q : SourcePt, q.caller = none → (backTo f.point.inside q).memberOf = f.point.memberOf := by
    intro q plain
    obtain ⟨inside, called⟩ := back_inside f.point.inside plain
    rw [memberOf_uncalled called, memberOf_uncalled uncalled, inside]
  have onward : ∀ {callers : List (Frame SourcePt)} {g : Frame SourcePt} {q : SourcePt}, Tracked c f callers →
      g.act = f.act → g.point = backTo f.point.inside q → q.caller = none → Tracked c g callers :=
    fun {callers g q} linked act point plain => tracked_on linked (back q plain) (back_inside _ plain).1 f callers rfl g act point
  have resumes : ∀ {g : Frame SourcePt} {q : SourcePt}, g.point = backTo f.point.inside q →
      q.caller = none → g.point.inside = f.point.inside ∧ g.point.callAct? = none := by
    intro g q point plain
    rw [point]
    exact back_inside _ plain
  have reads : ∀ {g : Frame SourcePt} {q : SourcePt}, g.act = f.act → g.point = backTo f.point.inside q →
      q.caller = none → g.readAct = reaching f.point.inside f.act ∧ g.point = backTo g.point.inside q := by
    intro g q act point plain
    obtain ⟨inside, called⟩ := back_inside f.point.inside plain
    refine ⟨?_, by rw [point, inside]⟩
    show (g.point.callAct?.getD ((g.point.inside.map (·.base)).getD g.act)) = _
    simp only [point, called, inside, act, Option.getD_none, reaching]
  unfold siteRow
  split
  · exact .outside _
  rename_i body fn
  split
  · rename_i form
    split
    rotate_left
    · refine readRefs_finishes _ (fun refs => .finish _ fun callers linked => .inl ?_) _ _
      refine tracked_on linked ?_ rfl
      rw [memberOf_uncalled uncalled]
      exact memberOf_uncalled (pt := { f.point with caller := some (.launch none refs f.point.inside) }) rfl
    split
    · exact .outside _
    rename_i ms ok
    split
    · exact .outside _
    rename_i last target found
    obtain ⟨p, final, eq⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨a, follows, eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    refine .finish _ fun callers linked =>
      .inr ⟨ms, _, _, rfl, tracked_on linked (back _ rfl) (back_inside _ rfl).1, fun d g act point rest => ?_⟩
    obtain ⟨own, there⟩ := reads act point rfl
    refine run_stack hs form (base := reaching f.point.inside f.act)
      (F := siteMember c.base.params c.base.source s body f.point.inside f.act f.point.refs) (fun p' final' => ?_)
      ⟨onward linked act point rfl, rest⟩ (fun _ _ => member_begins) ?parent f.origin
      s.positions [] ms d rfl ok
    case parent =>
      intro pos e ok w hw
      have back := resumes point rfl
      rw [act, back.1, back.2]
      refine ⟨rfl, ?_⟩
      unfold siteMember at ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      split at ok
      · cases ok; cases hw
      · cases ok
        simp only [next_inside, Option.some.injEq] at hw
        subst w
        exact ⟨rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    obtain rfl : last = p' := Option.some.inj (final.symm.trans final')
    exact .leave s body target hs form rfl final fn follows own there
  · rename_i form
    have form : s.form ≠ .run := form
    split
    · rename_i pi first _ lower upper refs inside info entered role
      have entered : enterWith body.body s.first 0 = some (first, _) := entered
      refine .finish _ fun callers linked =>
        .inr ⟨_, _, _, rfl, tracked_on linked (back _ rfl) (back_inside _ rfl).1, fun d g act point rest => ?_⟩
      obtain ⟨own, there⟩ := reads act point rfl
      refine loop_stack (fn := s.fn) (p := s.first ++ [0]) (base := reaching f.point.inside f.act)
        (.finish s hs form rfl rfl own there) ⟨onward linked act point rfl, rest⟩
        (memberOf_next (loopMember s.fn body f.point.inside f.act s.first pi (f.point.refs.map (·.1)))
          { fn := s.fn, pos := first.1, phase := first.2 })
        (fun w hw => ?_) (fun h at_ => ?_) f.origin _ d fun e he => ?_
      · rw [next_inside] at hw
        cases hw
        have back := resumes point rfl
        rw [act, back.1, back.2]
        exact ⟨rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · refine .iterate s body _ hs form rfl rfl fn entered ?_ ?_
        · rw [at_]
          exact memberOf_next _ _
        · rw [at_, next_inside]
          rfl
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
        rfl
    · exact .outside _

/-! ## Every row -/

/-- A row of a member that is no call goes on in it. -/
private theorem member_leads {w : MemberAt} {own : ActId} {src : Control SourcePt} {G : SourcePt → Prop}
    (from_ : src.Settled (Bare c)) (settled : (w.control own src).Settled G)
    (straight : (w.control own src).Straight) {F' : SourcePt → Prop}
    (goes : ∀ q, F' (w.next q)) : (w.control own src).Leads (fun p => p.memberOf = none) F' := by
  cases src with
  | goto _ | join _ | joinOne _ _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicEnd _
  | host _ _ _ _ _ _ => exact goes _
  | ret _ | endExecution _ _ _ _ => exact True.intro
  | call _ _ _ _ | start _ _ _ _ _ => exact ⟨memberOf_bare from_.1, goes _⟩
  | tail _ _ _ => exact memberOf_bare from_
  | overlap _ _ _ => exact straight.elim
  | atomicBegin _ _ _ => exact ⟨settled.1, goes _⟩
  | close _ _ _ | input _ _ => exact from_.elim

variable {ty : SourceTyping} {env : Env}

/-- A continuation retains the saved names as well as the identity of its member. -/
def SameRole (q p : SourcePt) : Prop :=
  q.memberOf = p.memberOf ∧ q.inside = p.inside

theorem outside_of_free {p : SourcePt} (free : p.memberOf = none) : p.inside = none := by
  unfold SourcePt.memberOf at free
  split at free
  · cases free
  · cases h : p.inside with
    | none => rfl
    | some w => rw [h] at free; cases free

/-- Away from a site a fresh function starts outside any member, and
each continuation retains its frame's member with all it was installed with. -/
theorem nonSiteMembers {b : Started SiteCode} {f : Frame SourcePt} {r : StrandReach}
    {before store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (good : b.code.Good f.point) (site : b.code.siteAt f.point = none)
    (row : execRow r (Code.rowAt b f.point f.act) before [] = .ok store events ctl)
    (settled : ctl.Settled b.code.Good) :
    ctl.Leads (fun p => p.memberOf = none) (SameMember f.point) := by
  have straight : ctl.Straight := by
    rcases b.code.rowAt_straight f.point f.act with straight | ⟨_, launched, _⟩
    · exact own_execRow_finishes r straight row
    · rw [site] at launched
      cases launched
  cases role : f.point.caller with
  | none =>
    have at_ : (Code.rowAt b f.point f.act : Row SourcePt) = b.code.plainRow f.point f.act := by
      show b.code.rowAt f.point f.act = _
      simp only [SiteCode.rowAt, site, role]
    rw [at_] at row
    have ends := (plainRow_ends texts role (fun _ _ _ fn info rows =>
      rows_stand accepts texts once (good_steady good role) fn info rows) f.act).exec row
    exact leads_of_settled ends straight (fun _ h => memberOf_bare h)
      fun _ h => sameMember_free (memberOf_plain role) (memberOf_bare h)
  | some caller =>
    cases caller with
    | call a =>
      have called : f.point.callAct? = some a := by simp only [SourcePt.callAct?, role]
      rcases call_row accepts texts once good role row with rfl | ⟨entry, args, g, rfl, plain, _⟩
      · exact True.intro
      · refine ⟨memberOf_plain plain, ?_⟩
        have here : f.point.memberOf = some (f.point.fn, f.point.pos, a) := by
          simp only [SourcePt.memberOf, called]
        have outside : f.point.inside = none := by simp only [SourcePt.inside, role]
        exact ⟨by rw [here]; rfl, by rw [called]; rfl, by rw [outside]; rfl⟩
    | member w =>
      have placed := good.placed
      unfold SiteCode.Placed at placed
      simp only [role] at placed
      have here : f.point.memberOf = some (w.fn, w.region, w.base) := by
        simp only [SourcePt.memberOf, SourcePt.callAct?, SourcePt.inside, role, Option.map_some]
      by_cases on : f.point.phase = memberReturnPhase
      · have at_ : (Code.rowAt b f.point f.act : Row SourcePt) = w.handBack f.act := by
          show b.code.rowAt f.point f.act = _
          simp only [SiteCode.rowAt, site, role, placed, on, beq_self_eq_true, ↓reduceIte]
        rw [at_] at row
        have ret := own_execRow_finishes r
          (w.handBack_finishes f.act (Q := fun ctl => ctl = .ret []) rfl) row
        subst ctl
        exact True.intro
      · have at_ : (Code.rowAt b f.point f.act : Row SourcePt) =
            w.row f.act (b.code.marking.plainRow { f.point with caller := none } f.act) := by
          show b.code.rowAt f.point f.act = _
          have on : (f.point.phase == memberReturnPhase) = false := by simpa using on
          simp only [SiteCode.rowAt, site, role, placed, on, Bool.false_eq_true, ↓reduceIte]
        rw [at_] at row
        obtain ⟨src, eq, from_⟩ := (w.row_ends f.act (K := Control.Settled (Bare b.code)) (out := RowFine)
          (K' := fun ctl => ∃ src, ctl = w.control f.act src ∧ src.Settled (Bare b.code))
          (fun src h => ⟨src, rfl, h⟩)
          (by decide +kernel) (plainRow_ends (c := b.code.marking) (pt := { f.point with caller := none })
            (marking_texts texts) rfl (fun fn pi s found info rows => marking_stands
              (good_stands (pt := f.point) accepts texts once good (.inr ⟨⟨w, role⟩, on⟩) fn pi s found info rows)) f.act)).exec row
        subst eq
        have uncalled : f.point.callAct? = none := by simp only [SourcePt.callAct?, role]
        have inside : f.point.inside = some w := by simp only [SourcePt.inside, role]
        exact member_leads from_ settled straight fun q => ⟨(memberOf_next w q).trans here.symm,
          (w.next_called q).trans uncalled.symm, (next_inside w q).trans inside.symm⟩
    | launch _ _ _ =>
      unfold SiteCode.Good at good
      simp only [role] at good
      rw [site] at good
      exact absurd good.1 (by simp)

/-- Any statement of the member and its saved names passes to each continuation. -/
theorem nonSiteContinuations {b : Started SiteCode} {f : Frame SourcePt} {r : StrandReach}
    {before store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (good : b.code.Good f.point) (site : b.code.siteAt f.point = none)
    (row : execRow r (Code.rowAt b f.point f.act) before [] = .ok store events ctl)
    (settled : ctl.Settled b.code.Good) (G : SourcePt → Prop)
    (keep : ∀ q : SourcePt, q.memberOf = f.point.memberOf → q.inside = f.point.inside → G q) :
    ctl.Leads (fun p => p.memberOf = none) G :=
  leads_mono (fun _ h => h) (fun q h => keep q h.1 h.2.2) (nonSiteMembers accepts texts once good site row settled)

/-- What `nonSiteMembers` gives of the member and its saved names. -/
theorem nonSiteRoles {b : Started SiteCode} {f : Frame SourcePt} {r : StrandReach}
    {before store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (good : b.code.Good f.point) (site : b.code.siteAt f.point = none)
    (row : execRow r (Code.rowAt b f.point f.act) before [] = .ok store events ctl)
    (settled : ctl.Settled b.code.Good) :
    ctl.Leads (fun p => p.memberOf = none) (fun p => SameRole p f.point) :=
  leads_mono (fun _ h => h) (fun _ h => ⟨h.1, h.2.2⟩) (nonSiteMembers accepts texts once good site row settled)

/-- The rows an execution of an accepted source's code runs keep `Tracked`. -/
theorem tracked_keeps {b : Started SiteCode} {last : Machine SourcePt}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) :
    Keeps (Tracked b.code) b env last where
  same := by
    intro g g' below _ point h
    unfold Tracked Linked at *
    rwa [point]
  entry := tracked_free (memberOf_plain b.code.entry_caller)
  rows := by
    intro m s st f callers store events ctl _ running fr home linked row
    have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
    have good : b.code.Good f.point := by
      obtain ⟨reach, _, found, _, _, _, frames⟩ := running
      exact (SourceStops.settled settle reach st (List.mem_of_find?_eq_some found)).1 f
        (by rw [frames]; exact List.mem_cons_self)
    cases site : b.code.siteAt f.point with
    | some s' =>
      have at_ : (Code.rowAt b f.point f.act : Row SourcePt) =
          siteRow b.code.base.params b.code.base.source s' f.point f.act := by
        show b.code.rowAt f.point f.act = _
        simp only [SiteCode.rowAt, site]
      rw [at_] at row
      exact own_execRow_finishes st.reach (launch_keeps site) row callers linked
    | none =>
      have settled := (settle.rows f.point f.act good).exec row
      have roles := nonSiteContinuations (b := b) (f := f) accepts texts once good site row settled
        (ResumesOn (Tracked b.code) (f :: callers)) (fun _ same inside => tracked_on linked same inside)
      refine .inl ?_
      cases ctl <;> first
        | exact roles
        | exact tracked_free roles
        | exact ⟨tracked_free roles.1, roles.2⟩

end MemberStacks

open MemberStacks

/-! ## The machines of an execution in order -/

/-- What a machine that ran members in order holds of the frames of its strands,
for the members of every site, those inside a member too.

- `frames`: whose activations they are (`SiteFrames`).
- `waits`: the activation whose statement a member's site is waits below the
  member, on the same stack.
- `follows`: directly below a member stands what follows it. -/
structure MemberFrames (c : SiteCode) (m : Machine SourcePt) : Prop where
  frames : SiteFrames m
  waits : ∀ st ∈ m.strands, ∀ above g below, st.frames = above ++ g :: below → ∀ fn p base,
    g.point.memberOf = some (fn, p, base) → ∃ h ∈ below, h.act = base
  follows : ∀ st ∈ m.strands, ∀ above g below, st.frames = above ++ g :: below → ∀ fn p base,
    g.point.memberOf = some (fn, p, base) → ∃ f rest, below = f :: rest ∧ AfterMember c fn p base f

private theorem linked_callers {c : SiteCode} : ∀ {fs : List (Frame SourcePt)},
    Stacked (Linked c) fs → callersStand fs = true
  | [], _ => rfl
  | g :: below, stack => by
    simp only [callersStand, Bool.and_eq_true]
    refine ⟨?_, linked_callers stack.2⟩
    cases called : g.point.callAct? with
    | none => rfl
    | some act =>
      obtain ⟨h, hh, eq⟩ := linked_base stack (fn := g.point.fn) (p := g.point.pos) (base := act)
        (by simp only [SourcePt.memberOf, called])
      show (below.any fun x => x.act == act) = true
      exact List.any_eq_true.mpr ⟨h, hh, by simp [eq]⟩

/-- Every machine an execution of an accepted source's code reaches without a
site's permission taken holds of its strands' frames what `MemberFrames` says. -/
theorem memberFrames_reached {ty : SourceTyping} {env : Env} {m : Machine SourcePt} {b : Started SiteCode}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) (reach : Reaches b env (Machine.start b) m)
    (none_ : NoneTaken m) : MemberFrames b.code m := by
  have good := goodFor (tracked_keeps accepts formed texts once) reach (.refl _) none_
  refine ⟨good.siteFrames fun _ h => linked_callers (Tracked.links h), fun st hst above g below eq fn p base some_ => ?_,
    fun st hst above g below eq fn p base some_ => ?_⟩
  all_goals
    have stack : Stacked (Linked b.code) (g :: below) :=
      Tracked.links ((good.stands st hst).stack.suffix ⟨above, eq.symm⟩)
  · exact linked_base stack some_
  · exact stack.1 fn p base some_

/-- The statement of a run's member goes on at the next member's, with nothing
between them. -/
theorem run_leads {c : SiteCode} (formed : SitesFormed c) {s : SourceSite} (hs : s ∈ c.sites) (form : s.form = .run)
    {before after : List SPos} {p q : SPos} (split_ : s.positions = before ++ p :: q :: after) {g : SourceFn}
    (fn : c.base.source.fn? s.fn = some g) : following g.body p = some (q, 0) := by
  have length : before.length + 1 < s.count := by
    have size := congrArg List.length split_
    simp only [SourceSite.positions, List.length_map, List.length_range, List.length_append, List.length_cons] at size
    omega
  have at_ : ∀ k, k < s.count → s.positions[k]? = some (s.member k) := fun k lt => by
    simp [SourceSite.positions, SourceSite.member, lt]
  have first : p = s.member before.length := by
    have := at_ before.length (by omega)
    rw [split_, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at this
    exact Option.some.inj this
  have second : q = s.member (before.length + 1) := by
    have := at_ (before.length + 1) length
    rw [split_, List.getElem?_append_right (Nat.le_succ _), Nat.succ_sub (Nat.le_refl _), Nat.sub_self] at this
    exact Option.some.inj this
  rw [first, second]
  exact (sitesFollow_of_formed formed).next s hs form g fn before.length length

#print axioms memberFrames_reached
#print axioms run_leads

end DescribeProof

end Kernel
