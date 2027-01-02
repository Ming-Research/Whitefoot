module

public import Whitefoot.DescribeProof.SiteResume
public import Whitefoot.DescribeProof.SitePlaces
public import Whitefoot.DescribeProof.SiteReturn

/-!
# Where a site's activation stands after a member's return (part L8, #2024)

Below a returning member stands the next one or, below the last, the starter
where its statement goes on (`MemberStacks.Below`). Either is the target of the
statement's one edge (`resumes`), and a statement control comes to begins with
no result an earlier row of it kept (`Fresh`), so its row lists no hidden slot.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SiteTargets

open _root_.Kernel.DescribeProof.Formed SiteEdges SiteResume MemberStacks FirstReads

/-! ## The phases control comes to -/

/-- Where a walk past a statement arrives: at a statement's first phase or the
join of its call, at the end of an atomic statement's block, at an empty loop
body's own point, or at a counted loop's update. -/
def Came (body : List Tree) (p : SPos × Nat) : Prop :=
  p.2 = 0 ∨ p.2 = 5 ∨ p.2 = 7 ∨ (p.2 = 1 ∧ prodAt body p.1 = some "loop_stmt") ∨
    (p.2 = 3 ∧ prodAt body p.1 = some "for_stmt")

theorem resume_came {body : List Tree} : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival),
    resumeCore body fuel here b i = some a → Came body a.1
  | 0, _, _, _, _, h => by simp [resumeCore] at h
  | fuel + 1, here, b, i, a, h => by
    cases block : blockAt body b with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_step block h with ⟨_, _, early | early⟩ | ⟨_, _, _, rest⟩
      · exact .inl early
      · exact .inr (.inl early)
      · rcases rest with ⟨kind, at_⟩ | ⟨_, _, r, inner, eq⟩ | ⟨kind, at_⟩ | ⟨_, at_⟩ | ⟨_, r, inner, eq⟩
        · rw [at_]
          exact .inr (.inr (.inr (.inl ⟨rfl, kind⟩)))
        · rw [← eq]
          exact resume_came fuel _ _ _ _ inner
        · rw [at_]
          exact .inr (.inr (.inr (.inr ⟨rfl, kind⟩)))
        · rw [at_]
          exact .inr (.inr (.inl rfl))
        · rw [← eq]
          exact resume_came fuel _ _ _ _ inner

/-- The continuation of a call statement that moves no part is a point `Fresh`
admits. -/
theorem continued_fresh {f : SourceFn} {pos : SPos} {s0 : Tree} (at_ : stmtAt f.body pos = some s0)
    (kind : s0.stmt.prod = "expr_stmt") (whole : partMove? (scopeAt f pos) s0.stmt = none) {target : Arrival}
    (next : followingWith f.body pos = some target) {pi : PosInfo}
    (info : posInfo f (stmtContinuation posInfo f pos target).1.1 = some pi) :
    Fresh (stmtContinuation posInfo f pos target).1.2 pi := by
  unfold stmtContinuation at info ⊢
  split at info
  · rename_i empty
    rw [ite_eq_left empty]
    obtain ⟨s1, there, eq⟩ := Option.map_eq_some_iff.1 info
    have is : pi.stmt = s1.stmt := by rw [← eq]
    have prod : ∀ {p : String}, prodAt f.body target.1.1 = some p → pi.stmt.prod = p := by
      intro p h
      unfold prodAt at h
      rw [there] at h
      rw [is]
      exact Option.some.inj h
    rcases resume_came _ _ _ _ _ next with h | h | h | ⟨h, k⟩ | ⟨h, k⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨h, prod k⟩)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨.inr h, prod k⟩))))
  · rename_i some_
    rw [ite_eq_right some_]
    have info : posInfo f pos = some pi := info
    obtain ⟨s1, there, eq⟩ := Option.map_eq_some_iff.1 info
    obtain rfl : s0 = s1 := Option.some.inj (at_.symm.trans there)
    subst eq
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl, kind, whole⟩))))

/-! ## The next member -/

/-- A member that is not a site's last goes on directly at the next. -/
theorem leads_next {s : SourceSite} {f : SourceFn} {before after : List SPos} {p q : SPos}
    (split : s.positions = before ++ p :: q :: after) (leads : s.leadsOn f p = true) :
    ∃ pre i, p = pre ++ [i] ∧ q = pre ++ [i + 1] ∧ followingWith f.body p = some ((q, 0), []) := by
  have at_ : ∀ {k : Nat} {r : SPos}, s.positions[k]? = some r →
      k < s.count ∧ r = s.first.dropLast ++ [s.first.getLast?.getD 0 + k] := by
    intro k r h
    unfold SourceSite.positions at h
    rw [List.getElem?_map] at h
    obtain ⟨j, hj, eq⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨lt, val⟩ := List.getElem?_eq_some_iff.1 hj
    rw [List.getElem_range] at val
    subst val
    rw [List.length_range] at lt
    exact ⟨lt, eq.symm⟩
  obtain ⟨_, here⟩ := at_ (k := before.length) (r := p) (by
    rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl)
  obtain ⟨more, there⟩ := at_ (k := before.length + 1) (r := q) (by
    rw [split, List.getElem?_append_right (Nat.le_succ _)]
    simp)
  refine ⟨_, _, here, by rw [there, Nat.add_assoc], ?_⟩
  simp only [SourceSite.leadsOn, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at leads
  rcases leads with last | next
  · exfalso
    obtain ⟨m, count⟩ : ∃ m, s.count = m + 1 := ⟨s.count - 1, by omega⟩
    have final : s.positions.getLast? = some (s.first.dropLast ++ [s.first.getLast?.getD 0 + m]) := by
      unfold SourceSite.positions
      rw [count, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
    rw [final, here] at last
    have same := congrArg List.getLast? (Option.some.inj last)
    simp only [List.getLast?_concat, Option.some.injEq] at same
    omega
  · rw [next, here, there]
    simp only [List.dropLast_concat, List.getLast?_concat, Option.getD_some, Nat.add_assoc]

/-! ## The frame below a returning member -/

section Whole

variable {R : Reader} {src : SourceProgram}

/-- What the activation that reached a site finds after a member returned from
`p`: the point its strand stands at is the target of the edge of the member's
statement (`GoesOn`), a join there is recorded at the arrival (`apart`), and the
row lists no hidden slot. -/
structure Resumed (R : Reader) (src : SourceProgram) (p : SourcePt) (f : Frame SourcePt) : Prop where
  source : R.InSource src p
  point : SPt.of f.point = SPt.of (PointReading.statement f.point)
  goes : ∀ st, R.stateAt src (SPt.of p) = some st →
    Formed.GoesOn (R.symbolic src) (R.derives src) (SPt.of p) (PointReading.statement p) (PointReading.statement f.point)
  apart : joinPoint p f.point = PointReading.statement f.point
  closed : (R.symbolic src).opens (PointReading.statement p) = []
  slots : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) (Code.rowAt (R.code src) f.point f.act) f.point
    f.readAct = []

/-- Away from a counted loop's header, from the point after its iterations and
from the edge out of a run, the row outside any member is the source's. -/
theorem plainRow_source {c : SiteCode} {pt : SourcePt} {act : ActId} (header : (pt.phase == 2) = false)
    (after : (pt.phase == loopLaunchPhase) = false) (leave : (pt.phase == runLeavePhase) = false) :
    c.plainRow pt act = sourceRowOf c.base.params c.base.source posInfo pt act := by
  unfold SiteCode.plainRow
  split
  · rfl
  · simp only [header, after, leave, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Identify the source expression and whether the return discards
its result, before following the edge to the next statement. -/
theorem member_source {act : ActId} {f g : Frame SourcePt}
    (below : Below (R.code src) act g.point f) (frame : MemberFrame (R.code src) act g) :
    ∃ site h s0, (R.source src).fn? g.point.fn = some h ∧
      MemberStatement (R.params src) (R.source src) site h g.point.pos s0 ∧
      (g.point.phase = memberReturnPhase → ∀ c rest k args, s0.stmt.kids = c :: rest →
        callOf (R.params src) (R.source src) (.node "expr" [c]) = some (k, args) →
          (R.params src).discarded { fn := g.point.fn, pos := g.point.pos } k = none) := by
  -- The member's statement, of a function of the source.
  obtain ⟨site, launched, fnEq, mem⟩ : ∃ s, Made (R.code src) s ∧ s.fn = g.point.fn ∧ g.point.pos ∈ s.positions := by
    cases below with
    | member s before after q launched fnEq split _ =>
      exact ⟨s, launched, fnEq, by rw [split]; exact List.mem_append_right _ List.mem_cons_self⟩
    | starter s _ _ launched fnEq last _ _ _ _ => exact ⟨s, launched, fnEq, List.mem_of_getLast? last⟩
  obtain ⟨h, _, _, _, fn_, made⟩ := launched g.point.pos mem
  have fn_ : (R.source src).fn? g.point.fn = some h := by rw [← fnEq]; exact fn_
  obtain ⟨s0, statement⟩ := member_statement made rfl
  have kept : g.point.phase = memberReturnPhase → ∀ c rest k args, s0.stmt.kids = c :: rest →
      callOf (R.params src) (R.source src) (.node "expr" [c]) = some (k, args) →
        (R.params src).discarded { fn := g.point.fn, pos := g.point.pos } k = none := by
    intro phase c rest k args kids call
    obtain ⟨k', ⟨h', s1, c', rest', args', found, at_, kids', call'⟩, none_⟩ := frame.undiscarded phase
    obtain rfl : h = h' := Option.some.inj (fn_.symm.trans found)
    obtain rfl : s0 = s1 := Option.some.inj (statement.at_.symm.trans at_)
    obtain ⟨rfl, _⟩ := List.cons.inj (kids.symm.trans kids')
    have same : (k, args) = (k', args') := Option.some.inj (call.symm.trans call')
    rw [(Prod.mk.inj same).1]
    exact none_
  exact ⟨site, h, s0, fn_, statement, kept⟩

theorem resumes (accepts : R.Accepts src) (reads : R.Reads src) {act : ActId}
    {f g : Frame SourcePt} (called : g.point.callAct? = some act) (returns : g.point.returnsMember = true)
    (below : Below (R.code src) act g.point f) (frame : MemberFrame (R.code src) act g) :
    Resumed R src g.point f := by
  have names : ∀ h ∈ (R.source src).fns, FnNamesOf Unhashed h := fun h hh => reads_unhashed reads hh
  obtain ⟨site, h, s0, fn_, statement, kept⟩ := member_source (R := R) (src := src) below frame
  have source : R.InSource src g.point := Option.isSome_iff_exists.2 ⟨h, fn_⟩
  have hh : h ∈ (R.source src).fns := List.mem_of_find?_eq_some fn_
  have named : g.point.fn = h.name := by
    have found := List.find?_some (p := fun k : SourceFn => k.name == g.point.fn) fn_
    exact (beq_iff_eq.1 found).symm
  have closed : (R.symbolic src).opens (PointReading.statement g.point) = [] := by
    have stands : PointReading.statement g.point =
        { g.point with phase := if g.point.phase == discardPhase then discardPhase else 0, caller := none } :=
      ite_eq_left (by rw [called]; rfl)
    refine opens_call reads (f := h) (s := site) (s0 := s0) ?_ ?_ ?_
    · rw [stands]
      exact fn_
    · rw [stands]
      show (if g.point.phase == discardPhase then discardPhase else 0) = 0 ∨ _
      split
      · exact .inr rfl
      · exact .inl rfl
    · rw [stands]
      exact statement
  cases below with
  | member s before after q launched' fnEq' split point =>
    obtain ⟨h0, _, _, _, fn0, made0⟩ := launched' g.point.pos (by
      rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    have fn0 : (R.source src).fn? g.point.fn = some h0 := by rw [← fnEq']; exact fn0
    obtain rfl : h = h0 := Option.some.inj (fn_.symm.trans fn0)
    obtain ⟨t0, statement0⟩ := member_statement made0 rfl
    obtain ⟨h1, _, _, _, fn1, made1⟩ := launched' q (by
      rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have fn1 : (R.source src).fn? g.point.fn = some h1 := by rw [← fnEq']; exact fn1
    obtain rfl : h = h1 := Option.some.inj (fn_.symm.trans fn1)
    obtain ⟨t1, statement1⟩ := member_statement made1 rfl
    obtain ⟨pre, i, here, there, next⟩ := leads_next split statement0.leads
    have goes : stmtContinuation posInfo h g.point.pos ((q, 0), []) = ((q, 0), []) := by
      rw [here, there]
      exact next_continuation (by rw [← here]; exact statement.at_) statement.kind
        (by rw [← there]; exact statement1.at_) statement1.kind
    have stands : PointReading.statement f.point = { fn := g.point.fn, pos := q } := by
      rw [point, ← fnEq']
      rfl
    have other : ¬ (PointReading.statement f.point == PointReading.statement g.point) = true := fun e => by
      have same := congrArg SourcePt.pos (beq_iff_eq.1 e)
      have leaving : PointReading.statement g.point =
          { g.point with phase := if g.point.phase == discardPhase then discardPhase else 0, caller := none } :=
        ite_eq_left (by rw [called]; rfl)
      rw [leaving, stands] at same
      have same : q = g.point.pos := same
      rw [here, there] at same
      have same := congrArg List.getLast? same
      simp only [List.getLast?_concat, Option.some.injEq] at same
      omega
    refine ⟨source, by rw [stands, point, ← fnEq']; rfl, fun st state => ?_, ite_eq_right other, closed, ?_⟩
    · have way := return_way accepts reads hh named statement returns kept next state
      rw [goes] at way
      rw [stands]
      exact way
    · refine SitePlaces.no_slots (.inl (by rw [point]; exact Nat.zero_lt_succ 3)) ?_
      have own : f.readAct = act :=
        Below.reads (c := R.code src) (pt := g.point) (.member s before after q launched' fnEq' split point)
      rw [own]
      exact member_begins (c := R.code src) names (by rw [point]; rfl) (by rw [point]; rfl) _ _ _
  | starter s h' target _ fnEq' last fn' next own point =>
    have fn' : (R.source src).fn? g.point.fn = some h' := by rw [← fnEq']; exact fn'
    obtain rfl : h = h' := Option.some.inj (fn_.symm.trans fn')
    have plain : f.point.caller = none := by rw [point]
    have stands := (SourcePt.reading_plain plain).2.1
    have fresh : ∀ k pi, (R.source src).fn? f.point.fn = some k → posInfo k f.point.pos = some pi →
        Fresh f.point.phase pi := by
      intro k pi found info
      rw [point] at found info ⊢
      have found : (R.source src).fn? g.point.fn = some k := by rw [← fnEq']; exact found
      obtain rfl : h = k := Option.some.inj (fn_.symm.trans found)
      exact continued_fresh statement.at_ statement.kind statement.whole next info
    have own : f.readAct = f.act := (SourcePt.reading_plain plain).1 _
    have goes : joinPoint g.point f.point = PointReading.statement f.point := by
      unfold joinPoint
      split
      · exact stands.symm
      · rfl
    refine ⟨source, by rw [stands], fun st state => ?_, goes, closed, ?_⟩
    · rw [stands, point, fnEq']
      exact return_way accepts reads hh named statement returns kept next state
    · have early : f.point.phase < 4 ∨ f.point.phase = 5 ∨ f.point.phase = 7 := by
        rw [point]
        show (stmtContinuation posInfo h g.point.pos target).1.2 < 4 ∨
          (stmtContinuation posInfo h g.point.pos target).1.2 = 5 ∨
          (stmtContinuation posInfo h g.point.pos target).1.2 = 7
        unfold stmtContinuation
        split
        · rcases resume_came _ _ _ _ _ next with h | h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        · exact .inl (show (1 : Nat) < 4 by decide)
      have header : (f.point.phase == 2) = false ∧ (f.point.phase == loopLaunchPhase) = false ∧
          (f.point.phase == runLeavePhase) = false := by
        have came : f.point.phase = 0 ∨ f.point.phase = 5 ∨ f.point.phase = 7 ∨ f.point.phase = 1 ∨
            f.point.phase = 3 := by
          rw [point]
          show (stmtContinuation posInfo h g.point.pos target).1.2 = 0 ∨ _
          unfold stmtContinuation
          split
          · rcases resume_came _ _ _ _ _ next with h | h | h | ⟨h, _⟩ | ⟨h, _⟩
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr (.inl h))
            · exact .inr (.inr (.inr (.inl h)))
            · exact .inr (.inr (.inr (.inr h)))
          · exact .inr (.inr (.inr (.inl rfl)))
        rcases came with h | h | h | h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
      refine SitePlaces.no_slots early ?_
      rw [own]
      show Begins _ ((R.code src).rowAt f.point f.act)
      unfold SiteCode.rowAt
      split
      · exact launch_begins names _ _ _
      · rw [plain]
        show Begins _ ((R.code src).plainRow f.point f.act)
        rw [plainRow_source header.1 header.2.1 header.2.2]
        exact fresh_begins names plain fresh _

end Whole

end SiteTargets
end DescribeProof
end Kernel
