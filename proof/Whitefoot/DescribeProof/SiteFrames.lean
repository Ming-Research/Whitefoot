module

public import Whitefoot.DescribeProof.StrandStacks
public import Whitefoot.DescribeProof.SiteRows

/-!
# The stack of a strand that ran a site of calls in order (part L8)

Directly below the frame of a member that is a call stands the next member's,
at its entry, or below the last the frame that reached the site, at the point
the site goes on at (`Below`). The rows an execution runs keep it
(`SourceRowsTo`), so each machine of an execution that takes no overlap site's
permission holds it (`Good`), and `siteFramesStand` reads `SiteFrames` off that.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

namespace MemberStacks

open ReadyArrivalsProof

/-! ## What stands below a member's frame -/

/-- Frame `f` stands directly below a member's frame at the point `pt`, whose
site the activation `act` reached.

- `member`: `f` is the next member's, at its entry.
- `starter`: the member is the site's last, and `f` is the frame that reached
  the site, at the point the site goes on at. -/
inductive Below (c : SiteCode) (act : ActId) (pt : SourcePt) (f : Frame SourcePt) : Prop
  | member (s : SourceSite) (before after : List SPos) (q : SPos) :
      Made c s → s.fn = pt.fn → s.positions = before ++ pt.pos :: q :: after → f.point = s.entry act q →
      Below c act pt f
  | starter (s : SourceSite) (g : SourceFn) (target : Arrival) :
      Made c s → s.fn = pt.fn → s.positions.getLast? = some pt.pos → c.base.source.fn? s.fn = some g →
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

/-- Below a member's frame stands what `Below` says, and the frame is a member's
(`MemberFrame`). -/
def Called (c : SiteCode) (g : Frame SourcePt) (below : List (Frame SourcePt)) : Prop :=
  (∀ act, g.point.callAct? = some act → ∃ f rest, below = f :: rest ∧ Below c act g.point f) ∧
    ∀ act, g.point.callAct? = some act → MemberFrame c act g

/-- `Called` of each frame of a stack. -/
abbrev Stack (c : SiteCode) : List (Frame SourcePt) → Prop := Stacked (Called c)

variable {c : SiteCode}

theorem parts {g : Frame SourcePt} {below : List (Frame SourcePt)} (h : Stack c (g :: below)) :
    (∀ act, g.point.callAct? = some act → ∃ f rest, below = f :: rest ∧ Below c act g.point f) ∧ Stack c below :=
  ⟨h.1.1, h.2⟩

theorem member_frame {g : Frame SourcePt} {below : List (Frame SourcePt)} (h : Stack c (g :: below)) {act : ActId}
    (called : g.point.callAct? = some act) : MemberFrame c act g := h.1.2 act called

/-- The activation a member's frame is read in is of a frame below it. -/
theorem Stack.caller : ∀ {below : List (Frame SourcePt)} {g : Frame SourcePt} {act : ActId},
    Stack c (g :: below) → g.point.callAct? = some act → ∃ h ∈ below, h.act = act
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

/-- Each call member has its launching activation below it in the stack. -/
theorem Stack.stand : ∀ {fs : List (Frame SourcePt)}, Stack c fs → Kernel.callersStand fs = true
  | [], _ => rfl
  | g :: below, stack => by
    simp only [Kernel.callersStand, Bool.and_eq_true]
    refine ⟨?_, Stack.stand (parts stack).2⟩
    cases called : g.point.callAct? with
    | none => rfl
    | some act =>
      obtain ⟨h, hh, eq⟩ := stack.caller called
      show (below.any fun x => x.act == act) = true
      exact List.any_eq_true.mpr ⟨h, hh, by simp [eq]⟩

private theorem called_free {q : SourcePt} (none_ : q.callAct? = none) : BeginsAny (Called c) q := by
  intro g below point
  refine ⟨fun act called => ?_, fun act called => ?_⟩ <;> (rw [point, none_] at called; cases called)

/-- The members a site begins stand as `Below` says, above the frame that
reached it. -/
theorem Stack.launch {s : SourceSite} (hs : Made c s) {act : ActId} {x : Frame SourcePt}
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
    · have entry : e.callAct? = some a := called
      rw [points.1] at entry
      have entry : act = a := Option.some.inj entry
      rw [← entry, home]
    · have returns : e.phase = memberReturnPhase := returns
      rw [points.1] at returns
      cases returns
    intro a called
    have entry : e.callAct? = some a := called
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

/-- The rows whose steps lead to `last` keep `Called`. -/
private theorem keeps {b : Started SiteCode} {env : Env} {last : Machine SourcePt} (known : SourceRowsTo b env last) :
    Keeps (Called b.code) b env last where
  same := by
    intro g g' below act point h
    refine ⟨fun a called => ?_, fun a called => ?_⟩
    · rw [point] at called ⊢
      exact h.1 a called
    · rw [point] at called
      obtain ⟨under, undiscarded⟩ := h.2 a called
      exact ⟨by rw [act]; exact under, by rw [point]; exact undiscarded⟩
  entry := called_free (uncalled_of_plain b.code.entry_caller)
  rows := by
    intro m s st f callers store events ctl taken running fr home stands row
    cases caller : f.point.callAct? with
    | none =>
      rcases known.plain taken running caller row with
        ⟨hk, straight⟩ | ⟨ms, cells, next, site, fn, last, target, rfl, _, _, gives⟩
      · exact .inl (leads_of_settled hk straight (fun _ => called_free)
          fun _ none_ _ _ _ g _ point => called_free none_ g _ point)
      · have plain : next.callAct? = none := uncalled_of_plain (by rw [gives.next_])
        refine .inr ⟨ms, cells, next, rfl, fun _ _ _ g _ point => called_free plain g _ point, fun d g act point rest => ?_⟩
        exact Stack.launch gives.made gives.fn gives.final gives.follows act (point.trans gives.next_)
          ⟨called_free plain g _ point, rest⟩ home site.positions [] ms d rfl gives.points
    | some act =>
      rcases known.member taken running caller row with rfl | ⟨entry, args, g, rfl, plain, callee⟩
      · exact .inl True.intro
      · refine .inl ⟨called_free plain, fun f' callers' eq x same point => ?_⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        have role : x.point.callAct? = some act := by rw [point]; rfl
        obtain ⟨y, rest, eq, under⟩ := stands.1 act caller
        refine ⟨fun act' called_ => ?_, fun act' called_ => ?_⟩ <;>
          obtain rfl : act = act' := Option.some.inj (role.symm.trans called_)
        · refine ⟨y, rest, eq, ?_⟩
          rw [point]
          cases under with
          | member site before after q hsite hfn split_ point =>
            exact .member site before after q hsite hfn split_ point
          | starter site g' target hsite hfn final hg follows same_ point =>
            exact .starter site g' target hsite hfn final hg follows same_ point
        · refine ⟨by rw [same]; exact (stands.2 act caller).under, fun returns => ?_⟩
          rw [point] at returns ⊢
          have returns : (if (b.code.base.params.discarded { fn := f.point.fn, pos := f.point.pos } g).isSome = true
              then discardPhase else memberReturnPhase) = memberReturnPhase := returns
          refine ⟨g, callee, ?_⟩
          split at returns
          · cases returns
          · rename_i no
            exact Option.not_isSome_iff_eq_none.mp no

/-- What each machine of an execution that takes no site's permission holds of
its strands. -/
abbrev Good (c : SiteCode) (m : Machine SourcePt) : Prop := GoodFor (Called c) m

/-- Every machine an execution passes on its way to `last` without a site's
permission taken is `Good`. Only the rows whose steps lead there are read. -/
theorem good {b : Started SiteCode} {env : Env} {m last : Machine SourcePt} (known : SourceRowsTo b env last)
    (reach : Reaches b env (Machine.start b) m) (rest : Reaches b env m last) : NoneTaken m → Good b.code m :=
  goodFor (keeps known) reach rest

end MemberStacks

/-- A machine of an execution that takes no site's permission is one
`SiteFrames` describes. Of the premises it takes only what the execution's rows
are (`SourceRowsTo`). -/
theorem siteFrames_reached {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (known : MemberStacks.SourceRowsTo (R.started src start received) env m)
    (ex : Execution (R.started src start received) env (m :: prior)) (none_ : NoneTaken m) : SiteFrames m :=
  (MemberStacks.good known
    (ReadyArrivalsProof.execution_reaches ex _ _ (ReadyArrivalsProof.fromStart_last m prior)) (.refl _) none_).siteFrames
    fun _ => MemberStacks.Stack.stand

theorem siteFramesStand : SiteFramesStand := by
  intro R _ _ src env _ _ premises sites _ m prior sofar
  exact siteFrames_reached ((sourceRows premises sites).to _) sofar.execution sofar.inOrder

end DescribeProof

end Kernel
