import Whitefoot.DescribeProof.Entries
import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.ConcurrencyProof.SourceStops
import Whitefoot.ConcurrencyProof.StrandOrigins
import Whitefoot.ConcurrencyProof.FirstFrames
import Whitefoot.SourceLaunches
import Whitefoot.SourceArguments

/-!
# The stack of a strand that ran members in order (part L8)

In an execution that takes no overlap site's permission, a strand runs a site's
members above the frame that reached it. `Good` is what each machine of such an
execution holds of its strands, kept by one case split over the step function
(`own`):

- each activation a strand runs in or owes to retire is of an origin the
  strand runs (`Machine.originsRun`), and the strand owns each of those
  (`Lineage.Owner`), so no two strands run one;
- directly below a member's frame stands the next member's, at its entry, or
  below the last the frame that reached the site, at the point the site goes on
  at (`Below`).

`siteFramesStand` reads `SiteFrames` off it. The rows of a source's code give
the points (`plain_row`, `member_row`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel

namespace DescribeProof

namespace MemberStacks

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof

/-! ## The origins a strand runs -/

/-- One member's turn in `Machine.originsRun`. -/
private def also (os : List StrandId) (x : StrandId × MemberKey) : List StrandId :=
  if !x.2.taken && os.contains x.2.origin then x.1 :: os else os

private theorem also_keeps {o : StrandId} : ∀ (ms : List (StrandId × MemberKey)) (os : List StrandId),
    o ∈ os → o ∈ ms.foldl also os
  | [], _, h => h
  | x :: ms, os, h => by
    refine also_keeps ms (also os x) ?_
    unfold also
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

/-- The members one site begins in order: `o` is the origin that reached it. -/
private def Ordered (o : StrandId) (news : List (StrandId × MemberKey)) : Prop :=
  ∀ w ∈ news, w.2.origin = o ∧ w.2.taken = false ∧ w.1 ≠ o

private theorem also_all {o : StrandId} : ∀ (news : List (StrandId × MemberKey)) (os : List StrandId),
    Ordered o news → o ∈ os → ∀ w ∈ news, w.1 ∈ news.foldl also os
  | [], _, _, _ => fun _ h => by cases h
  | x :: news, os, all, h => by
    obtain ⟨origin, taken, _⟩ := all x List.mem_cons_self
    have first : also os x = x.1 :: os := by
      simp [also, taken, origin, h]
    intro w hw
    rw [List.foldl_cons, first]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact also_keeps news _ List.mem_cons_self
    · exact also_all news _ (fun w h => all w (List.mem_cons_of_mem _ h)) (List.mem_cons_of_mem _ h) w hw

private theorem also_only {o : StrandId} : ∀ (news : List (StrandId × MemberKey)) (os : List StrandId),
    Ordered o news → ∀ i ∈ news.foldl also os, i ∈ os ∨ (o ∈ os ∧ ∃ w ∈ news, w.1 = i)
  | [], _, _, _, h => .inl h
  | x :: news, os, all, i, hi => by
    obtain ⟨origin, taken, other⟩ := all x List.mem_cons_self
    have rest := also_only news (also os x) (fun w h => all w (List.mem_cons_of_mem _ h)) i hi
    by_cases h : o ∈ os
    · have first : also os x = x.1 :: os := by simp [also, taken, origin, h]
      rw [first] at rest
      rcases rest with rest | ⟨_, w, hw, eq⟩
      · rcases List.mem_cons.mp rest with rfl | rest
        · exact .inr ⟨h, x, List.mem_cons_self, rfl⟩
        · exact .inl rest
      · exact .inr ⟨h, w, List.mem_cons_of_mem _ hw, eq⟩
    · have first : also os x = os := by simp [also, taken, origin, h]
      rw [first] at rest
      exact rest.imp id fun ⟨h', _⟩ => absurd h' h

private theorem also_alone {t : StrandId} : ∀ (ms : List (StrandId × MemberKey)),
    (∀ w ∈ ms, w.2.origin ≠ t) → ms.foldl also [t] = [t]
  | [], _ => rfl
  | x :: ms, none_ => by
    have first : also [t] x = [t] := by simp [also, none_ x List.mem_cons_self]
    rw [List.foldl_cons, first]
    exact also_alone ms fun w h => none_ w (List.mem_cons_of_mem _ h)

variable {P : Type} {m n : Machine P}

private theorem runs_eq (m : Machine P) (s : StrandId) : m.originsRun s = m.members.foldl also [s] := rfl

private theorem runs_self (m : Machine P) (s : StrandId) : s ∈ m.originsRun s :=
  also_keeps _ _ (List.mem_singleton.mpr rfl)

private theorem runs_same (h : n.members = m.members) : n.originsRun = m.originsRun := by
  funext s
  rw [runs_eq, runs_eq, h]

private theorem runs_append {news : List (StrandId × MemberKey)} (h : n.members = m.members ++ news)
    (s : StrandId) : n.originsRun s = news.foldl also (m.originsRun s) := by
  rw [runs_eq, runs_eq, h, List.foldl_append]

/-- What a site's members in order leave in the record of members and in the
frames they begin. -/
private theorem inOrder_records (o : StrandId) (site : Nat) :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      ∃ news, (inOrderMembers m o site i es).1.members = m.members ++ news ∧ Ordered o news ∧
        (∀ g ∈ (inOrderMembers m o site i es).2, ∃ w ∈ news, w.1 = g.act.1) ∧
        ∀ w ∈ news, ∃ g ∈ (inOrderMembers m o site i es).2, g.act.1 = w.1
  | [], m, _ => ⟨[], (List.append_nil _).symm, (fun _ h => by cases h), (fun _ h => by cases h), fun _ h => by cases h⟩
  | (entry, args) :: rest, m, i => by
    obtain ⟨news, members, all, frames, back⟩ := inOrder_records o site rest (inOrderNext m o site i args) (i + 1)
    rw [inOrderMembers_cons]
    refine ⟨(o ++ [(m.counts o).started], { origin := o, site, index := i, taken := false }) :: news, ?_, ?_, ?_, ?_⟩
    · exact members.trans (List.append_assoc _ _ _)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · refine ⟨rfl, rfl, fun eq => ?_⟩
        have := congrArg List.length eq
        simp at this
      · exact all w hw
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨w, hw, eq⟩ := frames g hg
        exact ⟨w, List.mem_cons_of_mem _ hw, eq⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨g, hg, eq⟩ := back w hw
        exact ⟨g, List.mem_cons_of_mem _ hg, eq⟩

private theorem startMembers_keep (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    {x : StrandId × MemberKey} :
    ∀ (es : List (P × List (String × Held))) (m : Machine P) (k : Nat), x ∈ m.members →
      x ∈ (startMembers m s o site cells r k es).1.members
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine startMembers_keep s o site cells r rest _ (k + 1) ?_
    unfold startNext
    rw [Machine.members_of_kept (emit_kept _ _ _)]
    exact List.mem_append_left _ h

/-- A site whose permission is taken records a member taken, where it has
one. -/
theorem startMembers_taken (s o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach)
    {es : List (P × List (String × Held))} (some_ : es ≠ []) (m : Machine P) (k : Nat) :
    ∃ x ∈ (startMembers m s o site cells r k es).1.members, x.2.taken = true := by
  cases es with
  | nil => exact absurd rfl some_
  | cons e rest =>
    obtain ⟨entry, args⟩ := e
    refine ⟨(o ++ [(m.counts o).started], { origin := o, site, index := k, taken := true }), ?_, rfl⟩
    rw [startMembers_cons]
    refine startMembers_keep s o site cells r rest _ (k + 1) ?_
    unfold startNext
    rw [Machine.members_of_kept (emit_kept _ _ _)]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-! ## What stands below a member's frame -/

/-- Frame `f` stands directly below a member's frame at the point `pt`, whose
site the activation `act` reached.

- `member`: `f` is the next member's, at its entry.
- `starter`: the member is the site's last, and `f` is the frame that reached
  the site, at the point the site goes on at. -/
inductive Below (c : SiteCode) (act : ActId) (pt : SourcePt) (f : Frame SourcePt) : Prop
  | member (s : SourceSite) (before after : List SPos) (q : SPos) :
      s ∈ c.sites → s.fn = pt.fn → s.positions = before ++ pt.pos :: q :: after → f.point = s.entry act q →
      Below c act pt f
  | starter (s : SourceSite) (g : SourceFn) (target : Arrival) :
      s ∈ c.sites → s.fn = pt.fn → s.positions.getLast? = some pt.pos → c.base.source.fn? s.fn = some g →
      followingWith g.body pt.pos = some target → f.act = act →
      f.point = { fn := s.fn, pos := (stmtContinuation posInfo g pt.pos target).1.1,
                  phase := (stmtContinuation posInfo g pt.pos target).1.2 } →
      Below c act pt f

/-- The frame `g` of a member of a site the activation `act` reached: its
origin is one below that activation's, and where it returns past its
statement's call, and not where the statement releases its results, it called a
function whose results no statement releases. -/
structure MemberFrame (c : SiteCode) (act : ActId) (g : Frame SourcePt) : Prop where
  under : ∃ k, g.act.1 = act.1 ++ [k]
  undiscarded : g.point.phase = memberReturnPhase →
    ∃ h, c.MemberCallee g.point h ∧ c.base.params.discarded { fn := g.point.fn, pos := g.point.pos } h = none

/-- Below each member's frame of a stack stands what `Below` says, and the
frame is a member's (`MemberFrame`). -/
def Stack (c : SiteCode) : List (Frame SourcePt) → Prop
  | [] => True
  | g :: below => ((∀ act, g.point.caller = some act → ∃ f rest, below = f :: rest ∧ Below c act g.point f) ∧
      ∀ act, g.point.caller = some act → MemberFrame c act g) ∧ Stack c below

variable {c : SiteCode}

theorem parts {g : Frame SourcePt} {below : List (Frame SourcePt)} (h : Stack c (g :: below)) :
    (∀ act, g.point.caller = some act → ∃ f rest, below = f :: rest ∧ Below c act g.point f) ∧ Stack c below :=
  ⟨h.1.1, h.2⟩

theorem member_frame {g : Frame SourcePt} {below : List (Frame SourcePt)} (h : Stack c (g :: below)) {act : ActId}
    (called : g.point.caller = some act) : MemberFrame c act g := h.1.2 act called

/-- The activation a member's frame is read in is of a frame below it. -/
private theorem Stack.caller : ∀ {below : List (Frame SourcePt)} {g : Frame SourcePt} {act : ActId},
    Stack c (g :: below) → g.point.caller = some act → ∃ h ∈ below, h.act = act
  | [], g, act, stack, called => by
    obtain ⟨_, _, eq, _⟩ := (parts stack).1 act called
    cases eq
  | f :: rest, g, act, stack, called => by
    obtain ⟨f', rest', eq, under⟩ := (parts stack).1 act called
    cases eq
    cases under with
    | member s before after q _ _ _ point =>
      obtain ⟨h, hh, eq⟩ := Stack.caller (g := f) (act := act) (parts stack).2 (by rw [point]; rfl)
      exact ⟨h, List.mem_cons_of_mem _ hh, eq⟩
    | starter _ _ _ _ _ _ _ _ same _ => exact ⟨f, List.mem_cons_self, same⟩

private theorem Stack.stand : ∀ {fs : List (Frame SourcePt)}, Stack c fs → Kernel.callersStand fs = true
  | [], _ => rfl
  | g :: below, stack => by
    simp only [Kernel.callersStand, Bool.and_eq_true]
    refine ⟨?_, Stack.stand (parts stack).2⟩
    cases called : g.point.caller with
    | none => rfl
    | some act =>
      obtain ⟨h, hh, eq⟩ := stack.caller called
      show (below.any fun x => x.act == act) = true
      exact List.any_eq_true.mpr ⟨h, hh, by simp [eq]⟩

private theorem Stack.plain {g : Frame SourcePt} {below : List (Frame SourcePt)} (none_ : g.point.caller = none)
    (stack : Stack c below) : Stack c (g :: below) :=
  ⟨⟨fun act called => (by rw [none_] at called; cases called),
    fun act called => (by rw [none_] at called; cases called)⟩,
    stack⟩

private theorem Stack.suffix {fs gs : List (Frame SourcePt)} (h : fs <:+ gs) (stack : Stack c gs) : Stack c fs := by
  obtain ⟨pre, rfl⟩ := h
  induction pre with
  | nil => exact stack
  | cons g pre ih => exact ih (parts (g := g) stack).2

/-- The members a site begins stand as `Below` says, above the frame that
reached it. -/
private theorem Stack.launch {s : SourceSite} (hs : s ∈ c.sites) {act : ActId} {x : Frame SourcePt}
    {callers : List (Frame SourcePt)} {g : SourceFn} {last : SPos} {target : Arrival}
    (fn : c.base.source.fn? s.fn = some g) (final : s.positions.getLast? = some last)
    (follows : followingWith g.body last = some target) (same : x.act = act)
    (point : x.point = { fn := s.fn, pos := (stmtContinuation posInfo g last target).1.1,
                         phase := (stmtContinuation posInfo g last target).1.2 })
    (stack : Stack c (x :: callers)) {o : StrandId} (home : act.1 = o) :
    ∀ (ps before : List SPos) (es : List (SourcePt × List (String × Held))) (d : Nat),
      s.positions = before ++ ps → es.map Prod.fst = ps.map (s.entry act) →
      Stack c (ReplayEffects.orderedFrames o d es ++ x :: callers)
  | [], _, es, _, _, points => by
    have none_ : es = [] := List.map_eq_nil_iff.mp points
    rw [none_]
    exact stack
  | _ :: _, _, [], _, _, points => by simp at points
  | p :: ps, before, (e, args) :: es, d, split_, points => by
    have points : e = s.entry act p ∧ es.map Prod.fst = ps.map (s.entry act) := by
      rw [List.map_cons, List.map_cons] at points
      exact List.cons.inj points
    refine ⟨⟨?_, fun a called => ⟨⟨d, ?_⟩, fun returns => ?_⟩⟩,
      Stack.launch hs fn final follows same point stack home ps (before ++ [p]) es (d + 1)
      (by rw [split_, List.append_assoc]; rfl) points.2⟩
    rotate_left
    · have entry : e.caller = some a := called
      rw [points.1] at entry
      have entry : act = a := Option.some.inj entry
      rw [← entry, home]
    · have returns : e.phase = memberReturnPhase := returns
      rw [points.1] at returns
      cases returns
    intro a called
    have entry : e.caller = some a := called
    rw [points.1] at entry
    have entry : act = a := Option.some.inj entry
    subst entry
    show ∃ f rest, ReplayEffects.orderedFrames o (d + 1) es ++ x :: callers = f :: rest ∧ Below c act e f
    rw [points.1]
    cases ps with
    | nil =>
      have none_ : es = [] := List.map_eq_nil_iff.mp points.2
      have here : last = p := by simpa [split_] using final.symm
      subst here
      rw [none_]
      exact ⟨x, callers, rfl, .starter s g target hs rfl final fn follows same point⟩
    | cons q ps =>
      cases es with
      | nil => exact absurd points.2 (by simp)
      | cons e' es =>
        obtain ⟨e', args'⟩ := e'
        have next : e' = s.entry act q := by
          have eq := points.2
          rw [List.map_cons, List.map_cons] at eq
          exact (List.cons.inj eq).1
        exact ⟨_, _, rfl, .member s before ps q hs rfl split_ next⟩

/-! ## The points a row goes on at -/

/-- A row that launches a site gives what `Stack.launch` takes. -/
structure Launch (c : SiteCode) (act : ActId) (ms : List (SourcePt × List (String × Held)))
    (next : SourcePt) (s : SourceSite) (g : SourceFn) (last : SPos) (target : Arrival) : Prop where
  site : s ∈ c.sites
  points : ms.map Prod.fst = s.positions.map (s.entry act)
  fn : c.base.source.fn? s.fn = some g
  final : s.positions.getLast? = some last
  follows : followingWith g.body last = some target
  next_ : next = { fn := s.fn, pos := (stmtContinuation posInfo g last target).1.1,
                   phase := (stmtContinuation posInfo g last target).1.2 }

private theorem siteRow_next {prm : RowParams} {src : Source} {s : SourceSite} {act : ActId}
    {ms : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
    (h : siteRow prm src s act = .finish (.overlap ms cells next)) :
    ∃ g last target, src.fn? s.fn = some g ∧ s.positions.getLast? = some last ∧
      followingWith g.body last = some target ∧
      next = { fn := s.fn, pos := (stmtContinuation posInfo g last target).1.1,
               phase := (stmtContinuation posInfo g last target).1.2 } := by
  unfold siteRow at h
  split at h
  · cases h
  · rename_i g fn
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i last target final
        obtain ⟨p, hp, found⟩ := Option.bind_eq_some_iff.mp final
        obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.mp found
        cases eq
        cases h
        exact ⟨g, last, target, fn, hp, ht, rfl⟩

/-- What the rows of an accepted source's code rest on: its reader's own
reasons have owners, its rows go on at points whose phase fits their
statement, and at each of those the row stands as an accepted source's does. -/
structure SourceRows (b : Started SiteCode) : Prop where
  texts : ReaderTexts b.code.base.params b.code.base.source
  settle : RowsSettle b b.code.Good
  stand : ∀ {pt : SourcePt} {f : SourceFn} {pi : PosInfo} {s : Tree}, b.code.Good pt → pt.caller = none →
    b.code.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi →
    (s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) →
    RowReasons.RowStands b.code.base.params b.code.base.source f pt s

/-- Acceptance gives them, where the code's sites are formed. -/
theorem SourceRows.of {b : Started SiteCode} {ty : SourceTyping} (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source) : SourceRows b :=
  ⟨texts, siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once,
    fun good plain fn info rows => SourceJoins.rows_stand accepts texts once good plain fn info rows⟩

/-- Each frame of a reached machine stands at such a point. -/
theorem SourceRows.reached {b : Started SiteCode} (known : SourceRows b) {env : Env} {m : Machine SourcePt}
    (reach : Reaches b env (Machine.start b) m) : ∀ st ∈ m.strands, ∀ f ∈ st.frames, b.code.Good f.point :=
  fun st mem => (SourceStops.settled known.settle reach st mem).1

/-- At a point that is no member's a row goes on at such points, or launches
a site, in every store. -/
theorem plain_row {b : Started SiteCode} (known : SourceRows b) {pt : SourcePt} (good : b.code.Good pt)
    (plain : pt.caller = none) {act : ActId} {r : StrandReach} {before after : Store} {events : List RowEvent}
    {ctl : Control SourcePt} (run : execRow r (Code.rowAt b.code pt act) before [] = .ok after events ctl) :
    (ctl.Settled (·.caller = none) ∧ ctl.Straight) ∨
      ∃ ms next s g last target, ctl = .overlap ms [] next ∧ b.code.siteAt pt = some s ∧
        Launch b.code act ms next s g last target := by
  cases site : b.code.siteAt pt with
  | none =>
    have row : Code.rowAt b.code pt act = sourceRowWith (fun q _ => q) b.code.base.params b.code.base.source posInfo pt act :=
      SiteCode.rowAt_base site act
    rw [row] at run
    exact .inl ⟨(RowReasons.sourceRowWith_ends (G := fun q : SourcePt => q.caller = none) known.texts
        (fun _ _ h => h) posInfo plain (known.stand good plain) act).exec run,
      own_execRow_finishes r (sourceRowWith_straight _ _ _ _ _ _) run⟩
  | some s =>
    right
    have phase := SiteCode.siteAt_phase site plain
    have row : (Code.rowAt b.code pt act : Row SourcePt) = siteRow b.code.base.params b.code.base.source s act := by
      show b.code.rowAt pt act = _
      simp only [SiteCode.rowAt, site, plain]
    have launched : ∃ ms next, ctl = .overlap ms [] next := by
      rcases siteRow_launches b.code.base.params b.code.base.source s act with ⟨why, stop⟩ | ⟨_, ms, next, _, _, launch⟩
      · rw [row, stop] at run
        cases run
      · rw [row, launch] at run
        cases run
        exact ⟨ms, next, rfl⟩
    obtain ⟨ms, next, rfl⟩ := launched
    obtain ⟨finish, _, _, _, points, _⟩ := sourceSiteArguments b.code pt s act r before after [] events ms [] next site plain
      phase run
    obtain ⟨g, last, target, fn, final, follows, eq⟩ := siteRow_next (row.symm.trans finish)
    exact ⟨ms, next, s, g, last, target, rfl, rfl, List.mem_of_find?_eq_some site, points, fn, final, follows, eq⟩

/-- A member's row makes its statement's call or returns. -/
theorem member_row {b : Started SiteCode} (known : SourceRows b) {pt : SourcePt} {caller : ActId}
    (member : pt.caller = some caller) {act : ActId} {r : StrandReach} {before after : Store}
    {events : List RowEvent} {ctl : Control SourcePt}
    (run : execRow r (Code.rowAt b.code pt act) before [] = .ok after events ctl) :
    ctl = .ret [] ∨ ∃ entry args g, ctl = .call entry args [] (memberReturn b.code.base.params g pt.fn pt.pos caller) ∧
      entry.caller = none ∧ b.code.MemberCallee pt g := by
  cases site : b.code.siteAt pt with
  | none =>
    have row : (Code.rowAt b.code pt act : Row SourcePt) = .outside "a member entry without its site" := by
      show b.code.rowAt pt act = _
      simp only [SiteCode.rowAt, site, sourceRowOf, sourceRowWith, member]
    rw [row] at run
    cases run
  | some s =>
    cases returns : pt.returnsMember with
    | true =>
      have row : (Code.rowAt b.code pt act : Row SourcePt) = .finish (.ret []) := by
        show b.code.rowAt pt act = _
        simp only [SiteCode.rowAt, site, member, returns, ↓reduceIte]
      rw [row] at run
      cases run
      exact .inl rfl
    | false =>
      have phase : pt.phase = 0 := by
        have at_ := List.find?_some site
        simp only [member, returns, Option.isSome_some, ↓reduceIte, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at at_
        exact at_.2.1
      obtain ⟨g, entry, args, dests, next, rfl, callee, plain⟩ := b.code.member_execRow member phase run
      refine .inr ⟨entry, args, g, rfl, ?_, callee⟩
      have none_ : (PointReading.statement pt).caller = none := by
        simp [PointReading.statement, member]
      have begins : (PointReading.statement pt).phase = 0 := by
        simp [PointReading.statement, member, phase, discardPhase]
      have good : b.code.Good (PointReading.statement pt) :=
        .inl ⟨none_, by rw [begins]; show (0 : Nat) ≠ 10; decide, fun _ _ => .begin (.inl begins)⟩
      have ends := (RowReasons.sourceRowWith_ends (mk := fun q _ => q) (G := fun q : SourcePt => q.caller = none)
        known.texts (fun _ _ h => h) posInfo none_ (known.stand good none_) caller).exec plain
      exact ends.1

/-! ## What a strand's record keeps -/

/-- What the record of a strand holds, `O` giving the origins each strand
runs. -/
structure Stands (c : SiteCode) (O : StrandId → List StrandId) (st : Strand SourcePt) : Prop where
  owned : ∀ act ∈ heldOf st.frames st.pending, act.1 ∈ O st.id
  homed : Homed st.frames
  stack : Stack c st.frames
  mode : st.mode.Settled fun q => q.caller = none

variable {O : StrandId → List StrandId} {st st' : Strand SourcePt} {f g : Frame SourcePt}
  {callers : List (Frame SourcePt)}

private theorem Stands.mono {O' : StrandId → List StrandId} (h : Stands c O st) (more : ∀ t, O t ⊆ O' t) :
    Stands c O' st :=
  ⟨fun act ha => more _ (h.owned act ha), h.homed, h.stack, h.mode⟩

/-- A record with the frames, or some off the top, and no activation the old one
does not hold. -/
private theorem Stands.fewer (h : Stands c O st) (id : st'.id = st.id) (frames : st'.frames <:+ st.frames)
    (drops : ∀ act ∈ dropsOf st'.pending, act ∈ heldOf st.frames st.pending)
    (mode : st'.mode.Settled fun q => q.caller = none) : Stands c O st' where
  owned := by
    intro act ha
    rw [id]
    rcases List.mem_append.mp ha with ha | ha
    · refine h.owned act (List.mem_append_left _ ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact List.mem_map.mpr ⟨x, frames.subset hx, rfl⟩
    · exact h.owned act (drops act ha)
  homed := fun x hx => h.homed x (frames.subset hx)
  stack := h.stack.suffix frames
  mode := mode

private theorem old_drops {ps : List Pending} (e : dropsOf ps = dropsOf st.pending) :
    ∀ act ∈ dropsOf ps, act ∈ heldOf st.frames st.pending := by
  intro act ha
  rw [e] at ha
  exact List.mem_append_right _ ha

/-- A record whose running frame goes on at another point. -/
private theorem Stands.top (h : Stands c O st) (fr : st.frames = f :: callers) (id : st'.id = st.id)
    (frames : st'.frames = g :: callers) (act : g.act = f.act) (org : g.origin = f.origin)
    (stack : Stack c (g :: callers)) (drops : dropsOf st'.pending = dropsOf st.pending)
    (mode : st'.mode.Settled fun q => q.caller = none) : Stands c O st' where
  owned := by
    have held : heldOf st'.frames st'.pending = heldOf st.frames st.pending := by
      simp only [heldOf, frames, fr, List.map_cons, act, drops]
    rw [held, id]
    exact h.owned
  homed := by
    have homed := h.homed
    rw [fr] at homed
    rw [frames]
    exact homed_cons (by rw [act, org]; exact homed f List.mem_cons_self) fun x hx =>
      homed x (List.mem_cons_of_mem _ hx)
  stack := by rw [frames]; exact stack
  mode := mode

private theorem Stands.rest (h : Stands c O st) (fr : st.frames = f :: callers) : Stack c callers := by
  have stack := h.stack
  rw [fr] at stack
  exact (parts stack).2

private theorem Stands.home (h : Stands c O st) (fr : st.frames = f :: callers) : f.origin ∈ O st.id := by
  rw [← h.homed f (by rw [fr]; exact List.mem_cons_self)]
  exact h.owned f.act (by rw [heldOf, fr]; exact List.mem_cons_self)

/-- A record with frames begun above the running one. -/
private theorem Stands.above (h : Stands c O st) (fr : st.frames = f :: callers) (id : st'.id = st.id)
    {fs : List (Frame SourcePt)} (frames : st'.frames = fs ++ g :: callers) (act : g.act = f.act)
    (org : g.origin = f.origin) (news : ∀ x ∈ fs, x.act.1 = x.origin ∧ x.act.1 ∈ O st.id)
    (stack : Stack c (fs ++ g :: callers)) (drops : dropsOf st'.pending = dropsOf st.pending)
    (mode : st'.mode.Settled fun q => q.caller = none) : Stands c O st' where
  owned := by
    intro a ha
    rw [id]
    rw [heldOf, frames, List.map_append, List.append_assoc] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact (news x hx).2
    · refine h.owned a ?_
      rw [List.map_cons, act, drops] at ha
      rw [heldOf, fr]
      exact ha
  homed := by
    have homed := h.homed
    rw [fr] at homed
    rw [frames]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (news x hx).1
    · exact homed_cons (by rw [act, org]; exact homed f List.mem_cons_self)
        (fun y hy => homed y (List.mem_cons_of_mem _ hy)) x hx
  stack := by rw [frames]; exact stack
  mode := mode

/-- A record whose running activation a self-tail transfer replaces with
another of its origin, and owes the drop of. -/
private theorem Stands.replaced (h : Stands c O st) (fr : st.frames = f :: callers) (id : st'.id = st.id)
    (frames : st'.frames = g :: callers) (act : g.act.1 = f.origin) (org : g.origin = f.origin)
    (plain : g.point.caller = none) (drops : dropsOf st'.pending = dropsOf st.pending ++ [f.act])
    (mode : st'.mode.Settled fun q => q.caller = none) : Stands c O st' where
  owned := by
    intro a ha
    rw [id]
    rw [heldOf, frames, drops] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, hx, eq⟩ := List.mem_map.mp ha
      rcases List.mem_cons.mp hx with here | hx
      · rw [← eq, here, act]
        exact h.home fr
      · refine h.owned a ?_
        rw [heldOf, fr]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_cons_of_mem _ hx, eq⟩)
    · rcases List.mem_append.mp ha with ha | ha
      · exact h.owned a (List.mem_append_right _ ha)
      · rw [List.mem_singleton.mp ha]
        exact h.owned f.act (by rw [heldOf, fr]; exact List.mem_cons_self)
  homed := by
    have homed := h.homed
    rw [fr] at homed
    rw [frames]
    exact homed_cons (act.trans org.symm) fun x hx => homed x (List.mem_cons_of_mem _ hx)
  stack := by rw [frames]; exact .plain plain (h.rest fr)
  mode := mode

private theorem Stands.goto {next : SourcePt} (h : Stands c O st) (plain : next.caller = none) :
    Stands c O (st.goto next) := by
  unfold Strand.goto
  split
  · rename_i f rest eq
    exact h.top (f := f) (g := { f with point := next }) (callers := rest) eq rfl rfl rfl rfl
      (.plain plain (h.rest eq)) rfl h.mode
  · exact h

/-! ## The records of a machine -/

variable {m n : Machine SourcePt}

/-- Every record of a machine stands. -/
private def AllStand (c : SiteCode) (O : StrandId → List StrandId) (m : Machine SourcePt) : Prop :=
  ∀ st ∈ m.strands, Stands c O st

private theorem keep (h : AllStand c O m) (same : n.strands = m.strands) : AllStand c O n := by
  intro st hst
  rw [same] at hst
  exact h st hst

private theorem set (h : AllStand c O m) {y : Strand SourcePt} (hy : Stands c O y) : AllStand c O (m.setStrand y) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  split
  · exact hy
  · exact h z hz

private theorem left (m : Machine SourcePt) (s : StrandId) (ks : List EvKind) (act : ActId) :
    ((m.emit s ks).dropActivation act).strands = m.strands := Machine.emit_strands m s ks

private theorem released (ps : List (Place × (Owned → List ObjId))) (q : List Pending) :
    dropsOf (q ++ ps.map fun (p, w) => Pending.release p w) = dropsOf q := by
  rw [dropsOf_append, dropsOf_map, List.append_nil]
  rintro ⟨_, _⟩
  rfl

private theorem before {ps q : List Pending} (none_ : dropsOf ps = []) : dropsOf (ps ++ q) = dropsOf q := by
  rw [dropsOf_append, none_, List.nil_append]

section Controls

variable {env : Env} {accs : List Access} {eff e : List Effect}

/-- A return. -/
private theorem returned {results : List Owned}
    (h : applyControl env m st f callers (.ret results) accs eff = .next n e) (hm : AllStand c O m)
    (hst : Stands c O st) (fr : st.frames = f :: callers) : AllStand c O n := by
  have empty : ([] : List (Frame SourcePt)) <:+ st.frames := List.nil_suffix
  have pops : callers <:+ st.frames := by
    rw [fr]
    exact List.suffix_cons _ _
  have here : f.act ∈ heldOf st.frames st.pending := by
    rw [heldOf, fr]
    exact List.mem_cons_self
  cases callers <;> simp only [applyControl] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       exact keep hm (Machine.emit_strands _ _ _))
    | (cases h
       refine set (keep hm (lifecycleWrite_strands (by assumption))) (hst.fewer rfl empty ?_ hst.mode)
       intro act ha
       rw [List.mem_singleton.mp ha]
       exact here)
    | (cases h
       exact set (keep hm ((writePairs_strands (by assumption)).trans (left _ _ _ _)))
         (hst.fewer rfl pops (old_drops rfl) hst.mode))
    | (cases h
       exact set (keep hm (Machine.lastReturn_strands _ _ _)) (hst.fewer rfl empty (old_drops rfl) hst.mode))

/-- A call, above the running frame at the point it resumes at. -/
private theorem called {entry resume : SourcePt} {args : List (String × Held)} {dests : List Place}
    (h : applyControl env m st f callers (.call entry args dests resume) accs eff = .next n e)
    (hm : AllStand c O m) (hst : Stands c O st) (fr : st.frames = f :: callers) (plain : entry.caller = none)
    (stack : Stack c ({ f with point := resume } :: callers)) : AllStand c O n := by
  simp only [applyControl] at h
  cases h
  refine set (keep hm ?_) ?_
  · rw [OwnStep.setCounts_strands, Machine.emit_strands]
  refine hst.above (g := { f with point := resume })
    (fs := [{ point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }])
    fr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨rfl, hst.home fr⟩
  · exact .plain plain stack
  · rfl
  · exact hst.mode

/-- A control of the construct table's rows at a point that is no member's. -/
private theorem control {ctl : Control SourcePt} (h : applyControl env m st f callers ctl accs eff = .next n e)
    (hm : AllStand c O m) (self : ∀ t, t ∈ O t) (hst : Stands c O st) (fr : st.frames = f :: callers)
    (top : f.point.caller = none) (hk : ctl.Settled fun q => q.caller = none) (straight : ctl.Straight) :
    AllStand c O n := by
  have rest := hst.rest fr
  have all : st.frames <:+ st.frames := List.suffix_refl _
  cases ctl with
  | goto next =>
    simp only [applyControl] at h
    cases h
    exact set hm (hst.top fr rfl rfl rfl rfl (.plain hk rest) rfl hst.mode)
  | call entry args dests resume => exact called h hm hst fr hk.1 (.plain hk.2 rest)
  | ret results => exact returned h hm hst fr
  | tail entry args rel =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         refine set (keep hm ?_) ?_
         · exact (OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _)
         · refine hst.replaced (g :=
             { point := entry, act := (f.origin, (m.counts f.origin).acts), dests := f.dests,
               origin := f.origin }) fr ?_ ?_ ?_ ?_ ?_ ?_ ?_
           · rfl
           · rfl
           · rfl
           · rfl
           · exact hk
           · exact (dropsOf_append _ _).trans (congrArg (· ++ [f.act]) (released _ _))
           · exact hst.mode)
  | start entry args dest next walk =>
    simp only [applyControl] at h
    cases h
    refine set ?_ (hst.top fr rfl rfl rfl rfl (.plain hk.2 rest) rfl hst.mode)
    intro x hx
    rw [Machine.emit_strands] at hx
    rcases List.mem_append.mp (show x ∈ m.strands ++ [_] from hx) with hx | hx
    · exact hm x hx
    · obtain rfl := List.mem_singleton.mp hx
      refine ⟨?_, homed_cons rfl (fun _ mem => by cases mem), .plain hk.1 True.intro, True.intro⟩
      intro act ha
      rw [List.mem_singleton.mp ha]
      exact self _
  | join next =>
    simp only [applyControl] at h
    cases h
    exact set hm (hst.top fr rfl rfl rfl rfl (.plain top rest) rfl ⟨rfl, hk⟩)
  | joinOne dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set hm (hst.top fr rfl rfl rfl rfl (.plain top rest) rfl ⟨rfl, hk⟩)
    · cases h
  | overlap members cells next => exact straight.elim
  | create kind walk v dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm ((OwnStep.setCounts_strands _ _ _).trans (create_strands (by assumption))))
        (hst.top fr rfl rfl rfl rfl (.plain hk rest) rfl hst.mode)
    · cases h
  | share o dest next =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact set (keep hm (OwnStep.share_strands (by assumption)))
        (hst.top fr rfl rfl rfl rfl (.plain hk rest) rfl hst.mode)
    · cases h
  | close handle dest next => exact hk.elim
  | scopeExit ends rel next =>
    simp only [applyControl] at h
    split at h
    · cases h
      refine set (keep hm ?_) (hst.top fr rfl rfl rfl rfl (.plain hk rest) (released _ _) hst.mode)
      split
      · rfl
      · exact Machine.emit_strands _ _ _
    · cases h
  | atomicBegin target header next =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         exact set (keep hm (OwnStep.begins_strands (by assumption))) (hst.fewer rfl all (old_drops rfl) hk))
  | atomicEnd next =>
    simp only [applyControl] at h
    split at h
    · rename_i ended
      cases h
      exact set (keep hm (OwnStep.complete_strands _ (by assumption)))
        (hst.top fr rfl rfl rfl rfl (.plain hk rest) (before (calm_complete ended).2) hst.mode)
    · cases h
  | host fn args waits dest writes next =>
    simp only [applyControl] at h
    split at h
    · split at h
      · cases h
      · cases h
        refine set (keep hm ?_) ?_
        · exact (Machine.emit_strands _ _ _).trans rfl
        · exact hst.top (g := { f with point := next }) fr rfl rfl rfl rfl (.plain hk rest) rfl hk
    · split at h
      · cases h
      · rename_i wrote
        split at h
        · rename_i stored
          cases h
          refine set (keep hm ?_) ?_
          · exact (lifecycleWrite_strands stored).trans ((writePairs_strands wrote).trans
              ((Machine.emit_strands _ _ _).trans rfl))
          · exact hst.top fr rfl rfl rfl rfl (.plain hk rest) rfl hst.mode
        · cases h
  | input => exact hk.elim
  | endExecution fn args status dest =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact keep hm ((OwnStep.setCounts_strands _ _ _).trans ((Machine.emit_strands _ _ _).trans rfl))

private theorem owed {p : Pending} (h : pendingStep m st p = .next n e) (hm : AllStand c O m)
    (hst : Stands c O st) : AllStand c O n := by
  have all : st.frames <:+ st.frames := List.suffix_refl _
  cases p with
  | release q walk =>
    simp only [pendingStep] at h
    split at h
    · rename_i ended
      cases h
      exact set (keep hm (release_strands (by assumption)))
        (hst.fewer rfl all (old_drops (before (calm_release ended).2)) hst.mode)
    · cases h
  | endOfLife o r =>
    simp only [pendingStep] at h
    split at h
    · rename_i ended
      cases h
      exact set (keep hm (endOfLife_strands (by assumption)))
        (hst.fewer rfl all (old_drops (before (calm_life ended).2)) hst.mode)
    · cases h
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact set (keep hm (Machine.emit_strands _ _ _)) (hst.fewer rfl all (old_drops rfl) hst.mode)

end Controls

/-! ## A step -/

/-- What a step of strand `s` leaves: it begins no member, or those of one
site, in order, whose origin the strand held and whose first activations it
holds after the step. -/
private def Leaves (c : SiteCode) (s : StrandId) (a n : Machine SourcePt) : Prop :=
  (n.members = a.members ∨ ∃ o news, n.members = a.members ++ news ∧ Ordered o news ∧
      (∃ x act, a.strand? s = some x ∧ act ∈ heldOf x.frames x.pending ∧ act.1 = o) ∧
      ∀ w ∈ news, ∃ y ∈ n.strands, y.id = s ∧ ∃ act ∈ heldOf y.frames y.pending, act.1 = w.1) ∧
    AllStand c n.originsRun n

private theorem Leaves.same {s : StrandId} {a n : Machine SourcePt} (members : n.members = a.members)
    (all : AllStand c a.originsRun n) : Leaves c s a n :=
  ⟨.inl members, by rw [runs_same members]; exact all⟩

/-- The machine `v` begun from `u` with a site's members in order, `st` being the
record of the strand that reached the site. -/
private theorem inOrder_leaves {a u v : Machine SourcePt} {s : StrandId} {x : Strand SourcePt}
    {ms : List (SourcePt × List (String × Held))} {next : SourcePt} {site : SourceSite} {fn : SourceFn} {last : SPos}
    {target : Arrival} (k : Nat) (uStrands : u.strands = m.strands)
    (uMembers : u.members = a.members)
    (vStrands : v.strands = (inOrderMembers u f.origin k 0 ms).1.strands)
    (vMembers : v.members = (inOrderMembers u f.origin k 0 ms).1.members)
    (hm : AllStand c a.originsRun m) (hs : a.strand? s = some x)
    (held : heldOf x.frames x.pending = heldOf st.frames st.pending) (id : st.id = s) (here : Present m s)
    (hst : Stands c a.originsRun st) (fr : st.frames = f :: callers)
    (gives : Launch c f.act ms next site fn last target) :
    Leaves c s a (v.setStrand
      { st with frames := (inOrderMembers u f.origin k 0 ms).2 ++ { f with point := next } :: callers }) := by
  have plain : next.caller = none := by rw [gives.next_]
  obtain ⟨news, grown, all, frames, back⟩ := inOrder_records f.origin k ms u 0
  have chain_ := Stack.launch gives.site (x := { f with point := next }) (callers := callers) gives.fn gives.final
    gives.follows rfl gives.next_ (.plain plain (hst.rest fr))
    (hst.homed f (by rw [fr]; exact List.mem_cons_self)) site.positions [] ms
    (u.counts f.origin).started rfl gives.points
  rw [← ReplayEffects.inOrder_frames f.origin k ms u 0] at chain_
  have homes : ∀ y ∈ (inOrderMembers u f.origin k 0 ms).2, y.act.1 = y.origin :=
    fun y hy => ((ordered f.origin k ms u 0).2.2 y hy).2.1
  have same : v.strands = m.strands :=
    vStrands.trans ((OwnStep.inOrderMembers_strands f.origin k ms u 0).trans uStrands)
  have records : v.members = a.members ++ news := by rw [vMembers, grown, uMembers]
  generalize made : { st with frames := (inOrderMembers u f.origin k 0 ms).2 ++ { f with point := next } :: callers } = y
  have yid : y.id = st.id := by rw [← made]
  have yframes : y.frames = (inOrderMembers u f.origin k 0 ms).2 ++ { f with point := next } :: callers := by
    rw [← made]
  have ypending : y.pending = st.pending := by rw [← made]
  have ymode : y.mode = st.mode := by rw [← made]
  have runs : (v.setStrand y).members = a.members ++ news := records
  have more : ∀ t, a.originsRun t ⊆ (v.setStrand y).originsRun t := by
    intro t i hi
    rw [runs_append runs]
    exact also_keeps news _ hi
  have mine : ∀ w ∈ news, w.1 ∈ (v.setStrand y).originsRun st.id := by
    rw [runs_append runs]
    exact also_all news _ all (hst.home fr)
  refine ⟨.inr ⟨f.origin, news, runs, all, ⟨x, f.act, hs, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [held, heldOf, fr]
    exact List.mem_cons_self
  · exact hst.homed f (by rw [fr]; exact List.mem_cons_self)
  · intro w hw
    obtain ⟨g, hg, eq⟩ := back w hw
    refine ⟨y, ?_, yid.trans id, g.act, ?_, eq⟩
    · obtain ⟨z, hz⟩ := here
      have there : z ∈ v.strands := by
        rw [same]
        exact List.mem_of_find?_eq_some hz
      refine List.mem_map.mpr ⟨z, there, ?_⟩
      simp only [foundId hz, yid, id, beq_self_eq_true, ↓reduceIte]
    · rw [heldOf, yframes]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩)
  · refine set (keep (fun z hz => (hm z hz).mono more) same) ?_
    refine (hst.mono more).above fr yid yframes rfl rfl ?_ chain_ (by rw [ypending]) (by rw [ymode]; exact hst.mode)
    intro z hz
    obtain ⟨w, hw, eq⟩ := frames z hz
    exact ⟨homes z hz, eq ▸ mine w hw⟩

private theorem emitted (m : Machine SourcePt) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).members = m.members := Machine.members_of_kept (emit_kept _ _ _)

/-- The launch of a site whose members run in order. -/
private theorem launched {env : Env} {accs : List Access} {eff e : List Effect} {a : Machine SourcePt} {s : StrandId}
    {x : Strand SourcePt} {ms : List (SourcePt × List (String × Held))} {next : SourcePt}
    {site : SourceSite} {fn : SourceFn} {last : SPos} {target : Arrival}
    (h : applyControl env m st f callers (.overlap ms [] next) accs eff = .next n e)
    (members : m.members = a.members) (hm : AllStand c a.originsRun m) (hs : a.strand? s = some x)
    (held : heldOf x.frames x.pending = heldOf st.frames st.pending) (id : st.id = s) (here : Present m s)
    (hst : Stands c a.originsRun st) (fr : st.frames = f :: callers)
    (gives : Launch c f.act ms next site fn last target) (none_ : NoneTaken n) : Leaves c s a n := by
  have some_ : ms ≠ [] := by
    intro empty
    have points := gives.points
    rw [empty] at points
    have no : site.positions = [] := List.map_eq_nil_iff.mp points.symm
    have final := gives.final
    rw [no] at final
    cases final
  simp only [applyControl] at h
  split at h
  · cases h
    obtain ⟨w, hw, taken⟩ := startMembers_taken st.id f.origin (m.counts f.origin).sites [] st.reach some_
      (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) 0
    have not := none_ w hw
    rw [taken] at not
    cases not
  · cases h
    exact inOrder_leaves _ rfl members (Machine.emit_strands _ _ _) (emitted _ _ _) hm
      hs held id here hst fr gives

private theorem own {b : Started SiteCode} (known : SourceRows b) {env : Env} {a : Machine SourcePt}
    (points : ∀ st ∈ a.strands, ∀ f ∈ st.frames, b.code.Good f.point)
    {s : StrandId} {e : List Effect} (h : stepStrand b env a s = .next n e) (none_ : NoneTaken n)
    (ha : AllStand b.code a.originsRun a) : Leaves b.code s a n := by
  obtain ⟨live, ⟨st, hs, active⟩, room⟩ := stepStrand_next_shape h
  have hst : Stands b.code a.originsRun st := ha st (List.mem_of_find?_eq_some hs)
  have same : st.frames <:+ st.frames := List.suffix_refl _
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i p ps owes
    have owes : st.pending = p :: ps := owes
    refine .same (Machine.members_of_kept (pendingStep_kept h)) (owed h ha (hst.fewer rfl same ?_ hst.mode))
    intro act hact
    refine List.mem_append_right _ ?_
    rw [owes]
    cases p with
    | drop _ => exact List.mem_cons_of_mem _ hact
    | release _ _ => exact hact
    | endOfLife _ _ => exact hact
  · split at h
    · simp only [rowStep] at h
      split at h
      · cases h
      · rename_i f callers fr
        have fr : st.frames = f :: callers := fr
        split at h
        · cases h
        · rename_i store evs ctl row
          have members : ((({ a with store } : Machine SourcePt).emit st.id
              (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)).members = a.members :=
            Machine.members_of_kept ((noteClaims_kept _ _).trans (emit_kept _ _ _))
          have strands : ((({ a with store } : Machine SourcePt).emit st.id
              (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)).strands = a.strands := by
            rw [Machine.noteClaims_strands, Machine.emit_strands]
          have hst' : Stands b.code a.originsRun { st with steps := st.steps + 1, completed := false } :=
            hst.fewer rfl same (old_drops rfl) hst.mode
          have quiet : ∀ {k : Control SourcePt}, (¬∃ ms cells next, k = .overlap ms cells next) →
              applyControl env ((({ a with store } : Machine SourcePt).emit st.id
                (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs))
                { st with steps := st.steps + 1, completed := false } f callers k (RowEvent.accesses evs)
                (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next n e →
              n.members = a.members := fun no step =>
            (congrArg (·.2.1) (applyControl_sites step no)).trans members
          cases caller : f.point.caller with
          | none =>
            rcases plain_row known (points st (List.mem_of_find?_eq_some hs) f (by rw [fr]; exact List.mem_cons_self))
              caller row with
              ⟨hk, straight⟩ | ⟨ms, next, site, fn, last, target, rfl, _, gives⟩
            · refine .same (quiet ?_ h) (control h (keep ha strands) (runs_self a) hst' fr caller hk straight)
              rintro ⟨_, _, _, rfl⟩
              exact straight
            · exact launched h members (keep ha strands) hs rfl (foundId hs : st.id = s) ⟨st, (strand?_same strands s).trans hs⟩
                hst' fr gives none_
          | some act =>
            rcases member_row known caller row with rfl | ⟨entry, args, g, rfl, plain, callee⟩
            · refine .same (quiet ?_ h) (returned h (keep ha strands) hst' fr)
              rintro ⟨_, _, _, eq⟩
              cases eq
            · refine .same (quiet ?_ h) (called h (keep ha strands) hst' fr plain ?_)
              · rintro ⟨_, _, _, eq⟩
                cases eq
              · have stack := hst.stack
                rw [fr] at stack
                refine ⟨⟨fun act' called_ => ?_, fun act' called_ => ⟨?_, fun returns => ⟨g, callee, ?_⟩⟩⟩, (parts stack).2⟩
                rotate_left
                · have eq : act = act' := Option.some.inj called_
                  subst eq
                  exact (member_frame stack caller).under
                · have returns : (if (b.code.base.params.discarded { fn := f.point.fn, pos := f.point.pos } g).isSome = true
                      then discardPhase else memberReturnPhase) = memberReturnPhase := returns
                  split at returns
                  · cases returns
                  · rename_i no
                    exact Option.not_isSome_iff_eq_none.mp no
                have eq : act = act' := Option.some.inj called_
                subst eq
                obtain ⟨x, rest, eq, under⟩ := (parts stack).1 act caller
                refine ⟨x, rest, eq, ?_⟩
                cases under with
                | member site before after q hsite hfn split_ point =>
                  exact .member site before after q hsite hfn split_ point
                | starter site g' target hsite hfn final hg follows same_ point =>
                  exact .starter site g' target hsite hfn final hg follows same_ point
    · rename_i ids cells next eq
      have mode : cells = [] ∧ next.caller = none := by
        have mode := hst.mode
        have eq : st.mode = .joining ids cells next := eq
        rw [eq] at mode
        exact mode
      split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i joined_
            cases h
            refine .same (Machine.members_of_kept ?_) (set (keep ha ?_) (Stands.goto (hst.fewer rfl same (old_drops rfl)
              True.intro) mode.2))
            · (rw [setStrand_kept, dropActivations_kept, emit_kept, joinResults_kept joined_,
                reduceCells_kept reduced, emit_kept]) <;> kept_close
            · exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ joined_).trans
                ((OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    · rename_i k dest writes next made eq
      have mode : next.caller = none := by
        have mode := hst.mode
        have eq : st.mode = .host k dest writes next made := eq
        rw [eq] at mode
        exact mode
      cases made with
      | none => cases h
      | some v =>
        try dsimp only at h
        split at h
        · rename_i stored
          cases h
          refine .same (Machine.members_of_kept ?_) (set (keep ha ?_) (Stands.goto (hst.fewer rfl same (old_drops rfl)
            True.intro) mode))
          · (rw [setStrand_kept, lifecycleWrite_kept stored, emit_kept]) <;> kept_close
          · exact (lifecycleWrite_strands stored).trans (Machine.emit_strands _ _ _)
        · cases h
    · rename_i o hd seen next eq
      have mode : hd.Settled ∧ next.caller = none := by
        have mode := hst.mode
        have eq : st.mode = .atomic o hd seen next := eq
        rw [eq] at mode
        exact mode
      refine .same (Machine.members_of_kept (atomicStep_kept h)) ?_
      simp only [atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h
           exact set (keep ha (Machine.emit_strands _ _ _)) (hst.fewer rfl same (old_drops rfl) mode))
        | (cases h
           exact set (keep ha (Machine.emit_strands _ _ _))
             (Stands.goto (hst.fewer rfl same (old_drops rfl) True.intro) mode.2))
        | (cases h
           exact set ha (hst.fewer rfl same (old_drops rfl) mode))

/-! ## Every machine -/

/-- What a machine that ran members in order holds of its strands. -/
structure Good (c : SiteCode) (m : Machine SourcePt) : Prop where
  stands : ∀ st ∈ m.strands, Stands c m.originsRun st
  owns : ∀ t, Present m t → ∀ o ∈ m.originsRun t, Owner m t o
  known : ∀ w ∈ m.members, Reserved m w.2.origin

private theorem present_mem {st : Strand SourcePt} (h : st ∈ m.strands) : Present m st.id :=
  present_ids.mpr (List.mem_map.mpr ⟨st, h, rfl⟩)

/-- The strands own the origins they run after a step too. -/
private theorem Leaves.good {b : Started SiteCode} {env : Env} {a : Machine SourcePt} {s : StrandId} {src : StepSource}
    (reach : Reaches b env (Machine.start b) a) (step : stepAt b env a src = some n) (who : src.concerns = s)
    (acts : src ≠ .terminate) (good : Good b.code a) (leaves : Leaves b.code s a n) : Good b.code n := by
  obtain ⟨members, stands⟩ := leaves
  have inv : Inv a := inv_reaches reach (inv_start b)
  have all := everyone reach
  have all' := everyone (reach.tail step)
  have rel : FrameStep.Rel s a n := who ▸ stepAt_rel inv step
  obtain ⟨x, y, hs, mv⟩ := (moved inv all step).resolve_left acts
  rw [who] at hs mv
  have hs : a.strand? s = some x := hs
  have mv : Moved a n s x y := mv
  have growth := mv.growth rel hs
  have known : ∀ w ∈ n.members, Reserved a w.2.origin := by
    intro w hw
    rcases members with same | ⟨o, news, grown, ordered_, ⟨x', act, hx, held, eq⟩, _⟩
    · exact good.known w (same ▸ hw)
    · rw [grown] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact good.known w hw
      · rw [(ordered_ w hw).1, ← eq]
        exact ((all s x' hx).owner act held).used
  refine ⟨stands, fun t ht o' ho' => ?_, fun w hw => growth.reserved (known w hw)⟩
  have old : Present a t → Owner n t o' := by
    intro was
    rcases members with same | ⟨o, news, grown, ordered_, ⟨x', act, hx, held, eq⟩, held'⟩
    · rw [runs_same same] at ho'
      exact growth.owner (good.owns t was o' ho')
    · rw [runs_append grown] at ho'
      rcases also_only news _ ordered_ o' ho' with ho' | ⟨runs, w, hw, rfl⟩
      · exact growth.owner (good.owns t was o' ho')
      · have mine : Owner a s o := eq ▸ (all s x' hx).owner act held
        have here : t = s := (good.owns t was o runs).unique mine was ⟨x', hx⟩
        obtain ⟨z, hz, id, act', held', eq'⟩ := held' w hw
        have there : n.strand? s = some z := by
          rw [← id]
          exact strand?_of_nodup (strandIds_nodup (reach.tail step)) hz
        rw [here, ← eq']
        exact (all' s z there).owner act' held'
  obtain ⟨z, hz⟩ := ht
  by_cases here : t = s
  · exact old (here ▸ ⟨x, hs⟩)
  · rcases mv.others t z here hz with was | ⟨begun, j, le, eq⟩
    · exact old ⟨z, was⟩
    · have alone : n.originsRun t = [t] := by
        refine also_alone _ fun w hw same => ?_
        have res := known w hw
        rw [same, eq] at res
        have := res _ j (List.prefix_refl _)
        omega
      rw [alone] at ho'
      rw [List.mem_singleton.mp ho']
      obtain ⟨p, frames⟩ := begun.frames
      exact (all' t z hz).owner (t, 0) (by rw [heldOf, frames]; exact List.mem_cons_self)

private theorem start_good (b : Started SiteCode) : Good b.code (Machine.start b) := by
  have entry : (Code.entry b : SourcePt).caller = none := by
    show b.code.base.source.entryPt.caller = none
    unfold Source.entryPt
    split
    · exact RowReasons.entryWith_caller _
    · rfl
  refine ⟨fun st hst => ?_, fun t ht o ho => ?_, fun _ hw => by cases hw⟩
  · obtain rfl := List.mem_singleton.mp hst
    refine ⟨fun act ha => ?_, homed_cons rfl (fun _ mem => by cases mem), .plain entry True.intro, True.intro⟩
    rw [show act = (Code.entryStart (P := SourcePt) b).act from List.mem_singleton.mp ha]
    exact runs_self _ _
  · obtain rfl : o = t := List.mem_singleton.mp ho
    obtain ⟨z, hz⟩ := ht
    have mem : z ∈ (Machine.start b : Machine SourcePt).strands := List.mem_of_find?_eq_some hz
    have id := foundId hz
    rw [List.mem_singleton.mp mem] at id
    have id : ([] : StrandId) = o := id
    subst id
    exact ⟨reservedNil _, self [], fun _ _ h => h⟩

/-- The host's production of an outcome changes the mode of the strand that
waits for it, and no other record. -/
theorem produced_record {env : Env} {a : Machine SourcePt} {t : StrandId} (step : produceStep env a t = some n) :
    ∃ z k dest writes next v, a.strand? t = some z ∧ z.mode = .host k dest writes next none ∧
      ∃ u : Machine SourcePt, u.strands = a.strands ∧
        n.strands = (u.setStrand { z with mode := .host k dest writes next (some v) }).strands := by
  unfold produceStep at step
  split at step
  · cases step
  · rename_i z hz
    split at step
    · rename_i k dest writes next eq
      split at step
      · dsimp only at step
        split at step
        · rename_i made
          cases step
          obtain ⟨u, wrote, rfl⟩ := produce_writes made
          exact ⟨z, k, dest, writes, next, _, hz, eq, u.markHost a.trace.size,
            (writePairs_strands wrote).trans (Machine.emit_strands _ _ _), rfl⟩
        · cases step
      · cases step
    · cases step

/-- A step of the host for a strand is its production of the strand's
outcome. -/
theorem host_produces {b : Started SiteCode} {env : Env} {a : Machine SourcePt} {t : StrandId}
    (step : stepAt b env a (.host t) = some n) : produceStep env a t = some n := by
  simp only [stepAt] at step
  split at step
  · exact step
  · cases step

/-- Every machine an execution reaches without a site's permission taken is
`Good`. -/
theorem good {b : Started SiteCode} (known : SourceRows b) {env : Env}
    (reach : Reaches b env (Machine.start b) m) : NoneTaken m → Good b.code m := by
  refine reaches_invariant (c := b) (env := env) (fun m : Machine SourcePt => NoneTaken m → Good b.code m)
    (fun _ => start_good b) ?_ reach
  intro a n src before_ ih step none_
  have was := ih fun x hx => none_ x (members_of_reaches before_ ((Reaches.refl a).tail step) hx)
  cases src with
  | terminate =>
    simp only [stepAt, terminateStep] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step
         exact ⟨was.stands, fun t ht o ho => ⟨(was.owns t ht o ho).used, (was.owns t ht o ho).under,
           (was.owns t ht o ho).longest⟩, was.known⟩)
  | host s =>
    have made := host_produces step
    obtain ⟨z, k, dest, writes, next, v, hz, eq, u, strands, same⟩ := produced_record made
    have stands := was.stands z (List.mem_of_find?_eq_some hz)
    have mode := stands.mode
    rw [eq] at mode
    refine Leaves.good before_ step rfl (by intro no; cases no) was
      (.same (Machine.members_of_kept (produce_kept made)) ?_)
    have waits : Stands b.code a.originsRun { z with mode := .host k dest writes next (some v) } :=
      ⟨stands.owned, stands.homed, stands.stack, mode⟩
    exact keep (set (keep was.stands strands) waits) same
  | strand s =>
    have by_ : stepBy b env a s = some n := step
    obtain ⟨n', e, next⟩ := stepBy_next by_
    simp only [stepBy, next] at by_
    split at by_
    · cases by_
      have leaves : Leaves b.code s a n' := own known (known.reached before_) next none_ was.stands
      exact Leaves.good before_ step rfl (by intro no; cases no) was leaves
    · cases by_

private theorem drops_eq : ∀ ps : List Pending,
    ps.filterMap (fun | .drop act => some act | _ => none) = dropsOf ps
  | [] => rfl
  | .drop act :: ps => congrArg (act :: ·) (drops_eq ps)
  | .release _ _ :: ps => drops_eq ps
  | .endOfLife _ _ :: ps => drops_eq ps

/-- `Good` gives `SiteFrames`. -/
theorem Good.siteFrames (h : Good c m) : SiteFrames m := by
  refine ⟨fun st hst => ⟨fun f hf => ?_, fun act ha => ?_⟩, fun st hst => (h.stands st hst).stack.stand,
    fun st hst st' hst' o ho ho' => ?_⟩
  · exact (h.stands st hst).owned _ (List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  · have ha : act ∈ dropsOf st.pending := by
      rw [← drops_eq]
      exact ha
    exact (h.stands st hst).owned _ (List.mem_append_right _ ha)
  · have here := present_mem hst
    have there := present_mem hst'
    exact (h.owns _ here o ho).unique (h.owns _ there o ho') here there

end MemberStacks

/-- A machine of an execution that takes no site's permission is one
`SiteFrames` describes. Of the premises it takes only what the rows of an
accepted source's code rest on. -/
theorem siteFrames_reached {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} (known : MemberStacks.SourceRows (R.started src start received))
    (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m) : SiteFrames m :=
  (MemberStacks.good known (ReadyArrivalsProof.execution_reaches ex _ _ (ReadyArrivalsProof.fromStart_last m prior)) none_).siteFrames

theorem siteFramesStand : SiteFramesStand := by
  intro R _ _ src env _ _ premises _ m prior sofar
  exact siteFrames_reached (.of premises.accepts.contexts premises.contexts.sites premises.rows.texts premises.rows.once)
    sofar.execution sofar.inOrder

end DescribeProof

end Kernel
