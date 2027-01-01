module

public import Whitefoot.ConcurrencyProof.OwedRows
public import Whitefoot.ConcurrencyProof.SourceTails
public import Whitefoot.SourceLaunches
public import Whitefoot.SourceSitesFollow
public import Whitefoot.ConcurrencyProof.JoinsOwed
public import Whitefoot.RowReasons

/-!
# No strand of an accepted source is stuck for a start's join

Each point an execution of a source's code reaches is one of the source's own,
whose phase fits its statement, one of a member's of a site, or the launch of a
site (`SiteCode.Good`). At each of them the row changes what is owed a join as
its control changes the contexts started and not joined (`rowAt_onward`): in an
accepted source by the construct table's rows, at an overlap site because no
join stands between two of its members, and in a member because no statement of
it starts a context, so that its own activation owes none (`SitesFollow`). So
the invariant of `JoinsOwed.lean` holds along every execution, and a reason of
chapter 12 a strand is stuck for is of an atomic statement's beginning, of its
guard or of a member that waits (`siteCode_contextStops`): never of a join, nor
of a start of a host function (`siteCode_joinsDefined`) [WAIT-3].

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

open DescribeProof.Formed OwedJoins OwedRows RowReasons

variable {c : SiteCode} {ty : SourceTyping} {pt : SourcePt} {act : ActId}

/-- A point stands in member `w` of a site: in its function and its region. -/
def SiteCode.InMember (c : SiteCode) (w : MemberAt) (pt : SourcePt) : Prop :=
  c.hasMember w = true ∧ c.base.source.fn? pt.fn = c.base.source.fn? w.fn ∧ w.region <+: pt.pos

/-- A point an execution of a source's code reaches: one of the source's own,
the entry or the return of a member that is a call, a point of another member,
within its region or past its end, or the launch of a site. -/
def SiteCode.Good (c : SiteCode) (pt : SourcePt) : Prop :=
  match pt.caller with
  | none => Steady c.base.source pt
  | some (.call _) => (pt.phase = 0 ∨ pt.returnsMember = true) ∧ c.callHeld pt.fn pt.pos = true
  | some (.member w) => c.hasMember w = true ∧ (pt.phase ≠ memberReturnPhase →
      Steady c.base.source { pt with caller := none } ∧ c.InMember w pt)
  | some (.launch range _ inside) => (c.siteAt pt).isSome = true ∧ Steady c.base.source { pt with caller := none } ∧
      ∀ w, inside = some w → c.InMember w pt ∧ (range = none → w.region ≠ pt.pos)

theorem SiteCode.Good.placed (h : c.Good pt) : c.Placed pt := by
  unfold SiteCode.Good at h
  unfold SiteCode.Placed
  cases role : pt.caller with
  | none => exact True.intro
  | some r =>
    cases r with
    | call _ =>
      simp only [role] at h
      exact h
    | member _ =>
      simp only [role] at h
      exact h.1
    | launch _ _ _ =>
      simp only [role] at h
      exact ⟨h.1, fun w eq => (h.2.2 w eq).1.1⟩

/-- The point whose owed joins an activation's point has: a launch outside any
member owes what the statement it launches does. -/
def SourcePt.starter (pt : SourcePt) : SourcePt :=
  match pt.caller with
  | some (.launch _ _ none) => { pt with caller := none }
  | _ => pt

/-- What the points of a code with sites owe: the source's own what
`sourceOwing` says, a launch outside any member the same, and a member's
nothing, since no statement of one starts a context (`SitesFollow`). -/
def siteOwing (src : Source) : Owing SourcePt (SPos × String) where
  owes pt := (sourceOwing src).owes pt.starter
  whole pt := (sourceOwing src).whole pt.starter
  place := (sourceOwing src).place
  launches := (sourceOwing src).launches
  joins := (sourceOwing src).joins
  starts := (sourceOwing src).starts
  near := (sourceOwing src).near

namespace SourceJoins

theorem onto_mono {P : Type} {G G' : P → Prop} (more : ∀ p, G p → G' p) {ctl : Control P} (h : ctl.Onto G) :
    ctl.Onto G' := by
  cases ctl <;> first
    | exact more _ h
    | exact ⟨more _ h.1, more _ h.2⟩
    | exact ⟨fun e he => more _ (h.1 e he), more _ h.2⟩
    | exact trivial

/-- A row that settles over one set of points and goes on at another's settles
over that. -/
theorem settles_onto {P : Type} {G G' : P → Prop} {row : Row P} (ends : RowEnds (Control.Settled G) RowFine row) :
    RowFinishes (Control.Onto G') row → RowEnds (Control.Settled G') RowFine row := by
  induction ends with
  | read p k _ ih =>
    intro goes
    cases goes with
    | read _ _ g => exact .read p k fun h => ih h (g h)
  | consume p k _ ih =>
    intro goes
    cases goes with
    | consume _ _ g => exact .consume p k fun h => ih h (g h)
  | write p v n _ ih =>
    intro goes
    cases goes with
    | write _ _ _ g => exact .write p v n (ih g)
  | claim p u k _ ih =>
    intro goes
    cases goes with
    | claim _ _ _ g => exact .claim p u k fun h => ih h (g h)
  | outside why fine => exact fun _ => .outside why fine
  | finish ctl h =>
    intro goes
    cases goes with
    | finish _ g =>
      refine .finish ctl ?_
      cases ctl <;> first
        | exact g
        | exact h
        | exact ⟨g.1, h.2.1, g.2⟩
        | exact ⟨h.1, g⟩

/-! ## Points that owe alike -/

theorem plain_self {n : SourcePt} (h : n.caller = none) : ({ n with caller := none } : SourcePt) = n := by
  cases n with
  | mk fn pos phase caller =>
    have h : caller = none := h
    subst h
    rfl

theorem starter_plain (h : pt.caller = none) : pt.starter = pt := by
  cases pt with
  | mk fn pos phase caller =>
    have h : caller = none := h
    subst h
    rfl

variable {src : Source}

theorem owes_plain (h : pt.caller = none) : (siteOwing src).owes pt = (sourceOwing src).owes pt := by
  show (sourceOwing src).owes pt.starter = _
  rw [starter_plain h]

theorem whole_plain (h : pt.caller = none) : (siteOwing src).whole pt = (sourceOwing src).whole pt := by
  show (sourceOwing src).whole pt.starter = _
  rw [starter_plain h]

/-- A point of a member owes nothing. -/
theorem inside_clear (h : pt.starter.caller ≠ none) :
    (siteOwing src).Clear pt ∧ ¬ (siteOwing src).whole pt :=
  ⟨fun _ owes => h owes.1, fun whole => h whole.1⟩

theorem inside_same {n : SourcePt} (here : pt.starter.caller ≠ none) (there : n.starter.caller ≠ none)
    (near : src.fn? n.fn = src.fn? pt.fn) : (siteOwing src).Same pt n :=
  ⟨fun _ => ⟨fun owes => absurd owes.1 there, fun owes => absurd owes.1 here⟩, fun whole => absurd whole.1 here, near⟩

theorem member_starter {w : MemberAt} (role : pt.caller = some (.member w)) : pt.starter.caller ≠ none := by
  unfold SourcePt.starter
  rw [role]
  show pt.caller ≠ none
  rw [role]
  exact Option.some_ne_none _

theorem next_starter (w : MemberAt) (q : SourcePt) : (w.next q).starter.caller ≠ none := by
  unfold MemberAt.next
  split
  · split <;> exact Option.some_ne_none _
  · exact Option.some_ne_none _

theorem next_near {w : MemberAt} {q : SourcePt} (h : src.fn? q.fn = src.fn? w.fn) :
    src.fn? (w.next q).fn = src.fn? w.fn := by
  unfold MemberAt.next
  split
  · split
    · exact h
    · rfl
  · rfl

/-- What a row of the source keeps, the code's sites keep. -/
theorem lift {ctl : Control SourcePt} (plain : pt.caller = none) (h : Onward src pt act ctl) :
    (siteOwing src).Keeps pt act ctl := by
  have same : ∀ {n : SourcePt}, n.caller = none → (sourceOwing src).Same pt n → (siteOwing src).Same pt n := by
    intro n hn h
    refine ⟨fun k => ?_, ?_, h.2.2⟩
    · rw [owes_plain plain, owes_plain hn]
      exact h.1 k
    · rw [whole_plain plain, whole_plain hn]
      exact h.2.1
  have clear : ∀ {n : SourcePt}, n.caller = none → (sourceOwing src).Clear n → (siteOwing src).Clear n := by
    intro n hn h k
    rw [owes_plain hn]
    exact h k
  have ends : ¬ (sourceOwing src).whole pt → ¬ (siteOwing src).whole pt := by
    rw [whole_plain plain]
    exact id
  cases ctl with
  | goto n | create _ _ _ _ n | share _ _ n | scopeExit _ _ n | atomicBegin _ _ n | atomicEnd n
  | host _ _ _ _ _ n => exact same h.2.1 h.1
  | call e _ _ r => exact ⟨clear h.2.1.1 h.1.1, same h.2.2.1 h.1.2⟩
  | ret _ => exact ⟨clear plain h.1.1, ends h.1.2⟩
  | tail e _ _ => exact ⟨clear h.2.1 h.1.1, clear plain h.1.2.1, ends h.1.2.2⟩
  | start e _ d n _ =>
    cases d with
    | none =>
      obtain ⟨entry, here, owes, whole⟩ := h.1
      refine ⟨clear h.2.1.1 entry, here, same h.2.2.1 owes, ?_⟩
      rw [whole_plain h.2.2.1]
      exact whole
    | some _ =>
      obtain ⟨entry, here, k, eq, new, more, whole, launch, near⟩ := h.1
      refine ⟨clear h.2.1.1 entry, here, k, eq, ?_, fun k' => ?_, ?_, launch, near⟩
      · rw [owes_plain plain]
        exact new
      · rw [owes_plain plain, owes_plain h.2.2.1]
        exact more k'
      · rw [whole_plain plain, whole_plain h.2.2.1]
        exact whole
  | join n => exact ⟨clear h.2.1 h.1.1, h.1.2⟩
  | joinOne _ n =>
    obtain ⟨here, k, eq, old, rest, whole, near, join⟩ := h.1
    refine ⟨here, k, eq, ?_, fun k' => ?_, ?_, near, join⟩
    · rw [owes_plain plain]
      exact old
    · rw [owes_plain plain, owes_plain h.2.1]
      exact rest k'
    · rw [whole_plain plain, whole_plain h.2.1]
      exact whole
  | overlap ms _ n => exact ⟨fun e he => clear (h.2.1 e he).1 (h.1.1 e he), same h.2.2.1 h.1.2⟩
  | close _ _ _ | input _ _ => exact h.1.elim
  | endExecution _ _ _ _ => exact trivial

/-! ## The points outside any member -/

/-- A point outside any member, whose phase fits its statement: one of the
source's own, or the launch of a counted loop. -/
def Fresh (c : SiteCode) (n : SourcePt) : Prop :=
  (n.caller = none ∨ ∃ range refs, n.caller = some (.launch (some range) refs none) ∧
    (c.siteAt n).isSome = true) ∧ Steady c.base.source { n with caller := none }

theorem fresh_of_steady {n : SourcePt} (h : Steady c.base.source n) : Fresh c n :=
  ⟨.inl h.1, by rw [plain_self h.1]; exact h⟩

theorem good_of_steady {n : SourcePt} (h : Steady c.base.source n) : c.Good n := by
  unfold SiteCode.Good
  rw [h.1]
  exact h

theorem good_steady (h : c.Good pt) (plain : pt.caller = none) : Steady c.base.source pt := by
  unfold SiteCode.Good at h
  rw [plain] at h
  exact h

theorem good_of_fresh {n : SourcePt} (h : Fresh c n) : c.Good n := by
  obtain ⟨none | ⟨range, refs, role, site⟩, steady⟩ := h
  · rw [plain_self none] at steady
    exact good_of_steady steady
  · unfold SiteCode.Good
    rw [role]
    exact ⟨site, steady, fun _ no => nomatch no⟩

/-- Where a member's transfer goes is a point of the member, or its end. -/
theorem next_good {w : MemberAt} (hw : c.hasMember w = true) {q : SourcePt} (h : Fresh c q)
    (near : c.base.source.fn? q.fn = c.base.source.fn? w.fn) : c.Good (w.next q) := by
  obtain ⟨bare, plain, ten, fits⟩ := h
  unfold MemberAt.next
  split
  · rename_i within
    have within : w.region <+: q.pos := List.isPrefixOf_iff_prefix.mp within
    rcases bare with none | ⟨range, refs, role, site⟩
    · simp only [none]
      exact ⟨hw, fun _ => ⟨⟨rfl, ten, fun f found => fits f (near.trans found)⟩, hw, rfl, within⟩⟩
    · simp only [role]
      refine ⟨?_, ⟨plain, ten, fits⟩, fun w' eq => ?_⟩
      · rw [siteAt_inside role]
        exact site
      · cases eq
        exact ⟨⟨hw, near, within⟩, fun no => nomatch no⟩
  · exact ⟨hw, fun no => absurd rfl no⟩

/-! ## The statements of a site -/

/-- A statement of a run is one of the source, and starts no context. -/
theorem run_statement (formed : SitesFormed c) (follow : SitesFollow c) {fn : String} {p : SPos}
    (run : c.inRun fn p = true) {f : SourceFn} (hf : c.base.source.fn? fn = some f) :
    ∃ t, stmtAt f.body p = some t ∧ spawnBinding? t = none := by
  obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp run
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at at_
  obtain ⟨⟨name, form⟩, here⟩ := at_
  obtain ⟨f', found, _, sound⟩ := formed s hs
  rw [name, hf] at found
  cases found
  simp only [form] at sound
  obtain ⟨e, made⟩ := sound.2.2.1 none ([], 0) [] p here
  obtain ⟨pi, info, _⟩ := siteMember_entry made
  unfold posInfo at info
  obtain ⟨t, at', _⟩ := Option.map_eq_some_iff.mp info
  have member : c.hasMember ⟨fn, p, ([], 0), [], [], [], []⟩ = true := by
    show (c.inRun fn p || _) = true
    rw [run, Bool.true_or]
  exact ⟨t, at', (follow.startless _ member f hf p t (List.prefix_refl _) at').1⟩

/-- A loop that is a site is a counted loop of the source. -/
theorem loop_statement (formed : SitesFormed c) {fn : String} {q : SPos} (loop : c.isLoop fn q = true) {f : SourceFn}
    (hf : c.base.source.fn? fn = some f) : ∃ t, stmtAt f.body q = some t ∧ spawnBinding? t = none := by
  obtain ⟨s, hs, at_⟩ := List.any_eq_true.mp loop
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at at_
  obtain ⟨⟨name, form⟩, first⟩ := at_
  obtain ⟨f', found, _, sound⟩ := formed s hs
  rw [name, hf] at found
  cases found
  have there : ∃ pi, posInfo f q = some pi ∧ pi.stmt.prod = "for_stmt" := by
    rw [← first]
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified =>
      simp only [kind] at sound
      obtain ⟨pi, info, prod, _⟩ := sound
      exact ⟨pi, info, prod⟩
  obtain ⟨pi, info, prod⟩ := there
  unfold posInfo at info
  obtain ⟨t, at', eq⟩ := Option.map_eq_some_iff.mp info
  subst eq
  have prod : t.stmt.prod = "for_stmt" := prod
  exact ⟨t, at', not_start (by rw [prod]; decide)⟩

/-- The statement at a point of the source's own, as its row stands there. -/
theorem stands_at (steady : Steady src pt) {f : SourceFn} (fn : src.fn? pt.fn = some f) {t : Tree}
    (at' : stmtAt f.body pt.pos = some t) : Stands src [] pt pt f t t.stmt :=
  ⟨fn, steady.1, rfl, rfl, steady.1, .inl rfl, steady.2.1, at', .inl rfl, steady.2.2 f fn⟩

theorem others_at {f : SourceFn} {p : SPos} {t : Tree} (at' : stmtAt f.body p = some t) (other : spawnBinding? t = none) :
    ∀ t', stmtAt f.body p = some t' → spawnBinding? t' = none := by
  intro t' at''
  rw [at'] at at''
  cases at''
  exact other

/-- No join point stands at a statement that binds no starting call. -/
theorem no_join {f : SourceFn} {p : SPos} {ph : Nat} (fits : Fits f.body p ph)
    (others : ∀ t', stmtAt f.body p = some t' → spawnBinding? t' = none) : ph ≠ 5 ∧ ph ≠ 6 := by
  have no : ¬ (ph = 5 ∨ ph = 6) := by
    intro h
    obtain ⟨t', r, at', start⟩ := fits.joins h
    rw [others t' at'] at start
    cases start
  exact ⟨fun h => no (.inl h), fun h => no (.inr h)⟩

/-- The launch of a counted loop and the exit past it make no join. -/
theorem launch_quiet : Quiet loopLaunchPhase := by
  unfold Quiet
  decide

theorem leave_quiet : Quiet (leavePhase 1) := by
  unfold Quiet
  decide

/-! ## The rows outside any member -/

/-- Each row outside any member changes what is owed a join as its control
says, and goes on outside any. -/
theorem plain_onward (accepts : sourceRejections c.base.params c.base.source ty = []) (formed : SitesFormed c)
    (follow : SitesFollow c) (texts : ReaderTexts c.base.params c.base.source) (steady : Steady c.base.source pt) :
    RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto (Fresh c)) (c.plainRow pt act) := by
  have plain := steady.1
  have up : ∀ ctl, Onward c.base.source pt act ctl →
      (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto (Fresh c) :=
    fun _ h => ⟨lift plain h, onto_mono (fun _ => fresh_of_steady) h.2⟩
  have source : RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto (Fresh c))
      (sourceRowOf c.base.params c.base.source posInfo pt act) := (sourceRow_onward accepts texts steady).mono up
  unfold SiteCode.plainRow
  split
  · exact source
  · rename_i f fn
    split
    · rename_i loop
      have loop := (Bool.and_eq_true_iff.mp loop).2
      obtain ⟨t, at', other⟩ := loop_statement formed loop fn
      have C := stands_at steady fn at'
      have others := others_at at' other
      obtain ⟨five, six⟩ := no_join C.fits others
      unfold loopHeaderRow
      split
      · exact .outside _
      · refine .read _ _ fun _ => .read _ _ fun _ => ?_
        split
        · split
          · refine readRefs_finishes _ (fun refs => .finish _ ?_) _ _
            have there : Next c.base.source pt { fn := pt.fn, pos := pt.pos, phase := loopLaunchPhase } :=
              C.next five six fn rfl (goes_own others launch_quiet)
            refine ⟨⟨fun k => ?_, ?_, rfl⟩, .inr ⟨_, _, rfl, isLoop_site loop _ _ _ _⟩, there.2⟩
            · rw [owes_plain plain]
              exact there.1.1 k
            · rw [whole_plain plain]
              exact there.1.2.1
          · exact .finish _ (up (.goto _) (C.next five six fn plain
              (goes_own others leave_quiet)))
        · exact .outside _
    · split
      · rename_i loop
        obtain ⟨t, at', other⟩ := loop_statement formed (Bool.and_eq_true_iff.mp loop).2 fn
        have C := stands_at steady fn at'
        have others := others_at at' other
        obtain ⟨five, six⟩ := no_join C.fits others
        unfold loopEndRow
        split
        · exact .outside _
        · refine .read _ _ fun _ => ?_
          split
          · exact .write _ _ _ (.finish _ (up (.goto _) (C.next five six fn plain
              (goes_own others (own_quiet (.inr (.inl rfl)))))))
          · exact .outside _
      · split
        · rename_i leave
          obtain ⟨t, at', other⟩ := run_statement formed follow (Bool.and_eq_true_iff.mp leave).2 fn
          have C := stands_at steady fn at'
          obtain ⟨five, six⟩ := no_join C.fits (others_at at' other)
          have named : c.base.source.fn? f.name = some f := by
            rw [C.name]
            exact fn
          refine RowFinishes.mono (of_edge fun a eq => ?_) up
          exact C.next five six named rfl
            (goes_through at' other (goes_next at' other eq) (.inl (following_stays at' eq)))
        · exact source

theorem finishes_and {P : Type} {Q Q' : Control P → Prop} {row : Row P} (h : RowFinishes Q row) :
    RowFinishes Q' row → RowFinishes (fun ctl => Q ctl ∧ Q' ctl) row := by
  induction h with
  | read p k _ ih =>
    intro other
    cases other with
    | read _ _ g => exact .read p k fun v => ih v (g v)
  | consume p k _ ih =>
    intro other
    cases other with
    | consume _ _ g => exact .consume p k fun v => ih v (g v)
  | write p v n _ ih =>
    intro other
    cases other with
    | write _ _ _ g => exact .write p v n (ih g)
  | claim p u k _ ih =>
    intro other
    cases other with
    | claim _ _ _ g => exact .claim p u k fun v => ih v (g v)
  | outside why => exact fun _ => .outside why
  | finish ctl h =>
    intro other
    cases other with
    | finish _ g => exact .finish ctl ⟨h, g⟩

/-! ## The rows of a member -/

/-- A control of a member's row, moved to its activation, changes nothing owed,
since the member owes nothing, and goes on in the member or at its end. -/
theorem control_onward {w : MemberAt} (hw : c.hasMember w = true) (role : pt.caller = some (.member w)) {q : SourcePt}
    (at_ : c.base.source.fn? q.fn = c.base.source.fn? w.fn) (own : c.base.source.fn? pt.fn = c.base.source.fn? w.fn)
    (still : ¬ (siteOwing c.base.source).starts q) {ctl : Control SourcePt}
    (h : (siteOwing c.base.source).Keeps q act ctl) (onto : ctl.Onto (Fresh c)) (straight : ctl.Straight) :
    (siteOwing c.base.source).Keeps pt act (w.control act ctl) ∧ (w.control act ctl).Onto c.Good := by
  have here := member_starter role
  have go : ∀ {n : SourcePt}, c.base.source.fn? n.fn = c.base.source.fn? q.fn → Fresh c n →
      (siteOwing c.base.source).Same pt (w.next n) ∧ c.Good (w.next n) := fun near fresh =>
    ⟨inside_same here (next_starter _ _) ((next_near (near.trans at_)).trans own.symm),
      next_good hw fresh (near.trans at_)⟩
  obtain ⟨none_, no⟩ := inside_clear (src := c.base.source) here
  cases ctl with
  | goto n | create _ _ _ _ n | share _ _ n | scopeExit _ _ n | atomicBegin _ _ n | atomicEnd n
  | host _ _ _ _ _ n => exact go h.2.2 onto
  | call e _ _ r =>
    have back := go h.2.2.2 onto.2
    exact ⟨⟨h.1, back.1⟩, good_of_fresh onto.1, back.2⟩
  | ret _ => exact ⟨⟨none_, no⟩, trivial⟩
  | tail e _ _ => exact ⟨⟨h.1, none_, no⟩, good_of_fresh onto⟩
  | start e _ d n _ => cases d <;> exact absurd h.2.1 still
  | join n =>
    have back := go h.2 onto
    exact ⟨⟨(inside_clear (next_starter _ _)).1, back.1.2.2⟩, back.2⟩
  | joinOne _ n => exact absurd h.1 still
  | overlap _ _ _ => exact straight.elim
  | close _ _ _ | input _ _ => exact h.elim
  | endExecution _ _ _ _ => exact ⟨trivial, trivial⟩

/-- Acceptance reads nothing of what an assignment displaces. -/
theorem marking_accepts (accepts : sourceRejections c.base.params c.base.source ty = []) :
    sourceRejections c.marking.base.params c.marking.base.source ty = [] := accepts

theorem member_onward (accepts : sourceRejections c.base.params c.base.source ty = []) (formed : SitesFormed c)
    (follow : SitesFollow c) (texts : ReaderTexts c.base.params c.base.source) {w : MemberAt}
    (role : pt.caller = some (.member w)) (steady : Steady c.base.source { pt with caller := none })
    (inside : c.InMember w pt) :
    RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good)
      (w.row act (c.marking.plainRow { pt with caller := none } act)) := by
  obtain ⟨hw, near, within⟩ := inside
  have straight : RowFinishes Control.Straight (c.marking.plainRow { pt with caller := none } act) :=
    c.marking.plainRow_finishes _ act (sourceRowWith_straight _ _ _ _ _ _) (fun _ => True.intro) fun _ _ _ _ => True.intro
  have still : ¬ (siteOwing c.base.source).starts { pt with caller := none } := by
    rintro ⟨f, t, fn, at', starts⟩
    have none_ := follow.startless w hw f (near.symm.trans fn) pt.pos t within at'
    unfold StartsContext at starts
    rw [none_.1, none_.2] at starts
    rcases starts with starts | starts <;> cases starts
  refine w.row_finishes act (fun _ h => ?_) (finishes_and
    (plain_onward (c := c.marking) (marking_accepts accepts) formed ⟨follow.next, follow.startless⟩
      (RowReasons.marking_texts texts) steady) straight)
  exact control_onward (q := { pt with caller := none }) hw role near near still h.1.1 h.1.2 h.2

theorem memberCall_onward {caller : ActId} (called : pt.caller = some (.call caller))
    (held : c.callHeld pt.fn pt.pos = true) :
    RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good)
      (memberCallRow c.base.params c.base.source pt caller) := by
  have here : pt.starter.caller ≠ none := by
    unfold SourcePt.starter
    rw [called]
    show pt.caller ≠ none
    rw [called]
    exact Option.some_ne_none _
  unfold memberCallRow
  split
  · exact .outside _
  · split
    · split
      · exact .outside _
      · split
        · rename_i callee
          obtain ⟨_, _, callee⟩ := Option.bind_eq_some_iff.mp callee
          refine callRow_ends_at fun e ps args r entry resumed => ?_
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
          have steady := entry_steady (src := c.base.source) entry
          have clear : (siteOwing c.base.source).Clear e := fun k => by
            rw [owes_plain steady.1]
            exact entry_clear (callOf_fn callee) entry k
          exact ⟨⟨clear, inside_same here (Option.some_ne_none _) rfl⟩, good_of_steady steady, .inr (memberReturn_returns ..), held⟩
        · exact .outside _
    · exact .outside _

/-! ## The rows of a site -/

/-- The members of a run owe what its first statement does. -/
theorem member_owed (formed : SitesFormed c) (follow : SitesFollow c) {s : SourceSite} (hs : s ∈ c.sites)
    (form : s.form = .run) {f : SourceFn} (fn : c.base.source.fn? s.fn = some f) : ∀ j, j < s.count →
      (∃ t, stmtAt f.body (s.member j) = some t ∧ spawnBinding? t = none) ∧
        ∀ x, Owed f.body (s.member j) 0 x ↔ Owed f.body s.first 0 x := by
  have at_ : ∀ j, j < s.count → ∃ t, stmtAt f.body (s.member j) = some t ∧ spawnBinding? t = none := fun j lt =>
    run_statement formed follow (inRun_of hs form (List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩)) fn
  intro j
  induction j with
  | zero => exact fun lt => ⟨at_ 0 lt, fun x => by simp [Owed, SourceSite.member]⟩
  | succ j ih =>
    intro lt
    refine ⟨at_ _ lt, fun x => ?_⟩
    obtain ⟨⟨t, there, other⟩, same⟩ := ih (by omega)
    obtain ⟨a, next, eq⟩ := Option.map_eq_some_iff.1 (follow.next s hs form f fn j lt)
    have owed : Owed f.body a.1.1 a.1.2 x ↔ Owed f.body (s.member j) 0 x :=
      (following_owed there next).trans (after_other there other)
    rw [eq] at owed
    exact owed.trans (same x)

/-- What a point that launches a site is: its phase fits its statement, it
stands in the member it launches from, and what it owes is what the statement
does outside any member and nothing inside one. -/
structure Launching (c : SiteCode) (pt : SourcePt) : Prop where
  steady : Steady c.base.source { pt with caller := none }
  inside : ∀ w, pt.inside = some w → c.InMember w pt
  outer : pt.inside = none → pt.starter = { pt with caller := none }
  inner : pt.inside ≠ none → pt.starter.caller ≠ none

theorem launching {s : SourceSite} (site : c.siteAt pt = some s) (good : c.Good pt) : Launching c pt := by
  have at_ := List.find?_some site
  unfold SiteCode.Good at good
  cases role : pt.caller with
  | none =>
    simp only [role] at good
    refine ⟨by rw [plain_self role]; exact good, fun w here => ?_, fun _ => ?_, fun some_ => ?_⟩
    · simp [SourcePt.inside, role] at here
    · rw [starter_plain role, plain_self role]
    · simp [SourcePt.inside, role] at some_
  | some r =>
    cases r with
    | call a => cases form : s.form <;> simp [role, form] at at_
    | member w =>
      simp only [role] at good
      have zero : pt.phase ≠ memberReturnPhase := by
        have zero : pt.phase = 0 := by
          cases form : s.form <;> simp [role, form] at at_
          exact at_.2.1
        rw [zero]
        decide
      obtain ⟨steady, within⟩ := good.2 zero
      refine ⟨steady, fun w' here => ?_, fun none_ => ?_, fun _ => member_starter role⟩
      · simp only [SourcePt.inside, role, Option.some.injEq] at here
        subst here
        exact within
      · simp [SourcePt.inside, role] at none_
    | launch range refs inside =>
      simp only [role] at good
      refine ⟨good.2.1, fun w here => (good.2.2 w ?_).1, fun none_ => ?_, fun some_ => ?_⟩
      · simpa only [SourcePt.inside, role] using here
      · simp only [SourcePt.inside, role] at none_
        subst none_
        simp only [SourcePt.starter, role]
      · simp only [SourcePt.inside, role, ne_eq] at some_
        unfold SourcePt.starter
        rw [role]
        cases inside with
        | none => exact absurd rfl some_
        | some w =>
          show pt.caller ≠ none
          rw [role]
          exact Option.some_ne_none _

/-- The starter of a site goes on at a point that owes what the launch does. -/
theorem back_onward (L : Launching c pt) {n : SourcePt} (h : Next c.base.source { pt with caller := none } n) :
    (siteOwing c.base.source).Same pt (backTo pt.inside n) ∧ c.Good (backTo pt.inside n) := by
  cases here : pt.inside with
  | none =>
    refine ⟨⟨fun k => ?_, ?_, h.1.2.2⟩, good_of_steady h.2⟩
    · show (siteOwing c.base.source).owes n k ↔ (sourceOwing c.base.source).owes pt.starter k
      rw [owes_plain h.2.1, L.outer here]
      exact h.1.1 k
    · show (sourceOwing c.base.source).whole pt.starter → (siteOwing c.base.source).whole n
      rw [whole_plain h.2.1, L.outer here]
      exact h.1.2.1
  | some w =>
    obtain ⟨hw, near, _⟩ := L.inside w here
    have there : c.base.source.fn? n.fn = c.base.source.fn? w.fn := Eq.trans h.1.2.2 near
    exact ⟨inside_same (L.inner (by rw [here]; exact Option.some_ne_none _)) (next_starter _ _) ((next_near there).trans near.symm),
      next_good hw (fresh_of_steady h.2) there⟩

/-- The first statement of a run cannot relaunch its own run. Reading
references preserves this restriction even though the lookup at the
second point only checks the phase. -/
theorem run_strict {s : SourceSite} (site : c.siteAt pt = some s) (good : c.Good pt)
    (form : s.form = .run) (w : MemberAt) (here : pt.inside = some w) : w.region ≠ pt.pos := by
  have at_ := List.find?_some site
  unfold SiteCode.Good at good
  cases role : pt.caller with
  | none => simp [SourcePt.inside, role] at here
  | some r =>
    cases r with
    | call _ => simp [SourcePt.inside, role] at here
    | member v =>
      simp only [SourcePt.inside, role, Option.some.injEq] at here
      subst v
      simp only [role, form, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at at_
      rw [← at_.1.2]
      exact at_.2.2
    | launch range refs inside =>
      cases range with
      | some _ => simp [role, form] at at_
      | none =>
        simp only [role] at good
        exact (good.2.2 w (by simpa only [SourcePt.inside, role] using here)).2 trivial

theorem run_under {s : SourceSite} (site : c.siteAt pt = some s) (good : c.Good pt)
    (form : s.form = .run) {w : MemberAt} (here : pt.inside = some w)
    {p : SPos} (mem : p ∈ s.positions) : w.region <+: p := by
  have under := ((launching site good).inside w here).2.2
  have ne := run_strict site good form w here
  have lt : w.region.length < pt.pos.length := by
    obtain ⟨tail, eq⟩ := under
    rw [← eq] at ne ⊢
    cases tail with
    | nil => simp at ne
    | cons _ _ => simp
  have first := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at first
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  rw [first.1.2]
  exact (List.prefix_of_prefix_length_le under (List.dropLast_prefix pt.pos)
    (by simp only [List.length_dropLast]; omega)).trans (List.prefix_append _ _)

/-- A run launched where its references have been read owes what it did. -/
theorem relaunch_onward (L : Launching c pt) (strict : ∀ w, pt.inside = some w → w.region ≠ pt.pos)
    (refs : List (String × Held))
    (site : (c.siteAt { pt with caller := some (.launch none refs pt.inside) }).isSome = true) :
    (siteOwing c.base.source).Same pt { pt with caller := some (.launch none refs pt.inside) } ∧
      c.Good { pt with caller := some (.launch none refs pt.inside) } := by
  refine ⟨?_, site, L.steady, fun w h => ⟨L.inside w h, fun _ => strict w h⟩⟩
  cases here : pt.inside with
  | none =>
    refine ⟨fun k => ?_, ?_, rfl⟩
    · show (sourceOwing c.base.source).owes { pt with caller := none } k ↔ (sourceOwing c.base.source).owes pt.starter k
      rw [L.outer here]
    · show (sourceOwing c.base.source).whole pt.starter → (sourceOwing c.base.source).whole { pt with caller := none }
      rw [L.outer here]
      exact id
  | some w => exact inside_same (L.inner (by rw [here]; exact Option.some_ne_none _)) (Option.some_ne_none _) rfl

/-- Where a run goes on from its last statement owes what that does. -/
theorem leave_goes {body : List Tree} {last : SPos} {next : Arrival} {called : Bool} (goes : Goes body last next.1)
    (others : ∀ t, stmtAt body last = some t → spawnBinding? t = none) :
    Goes body last (next.1.1, if next.1 == (last, 1) && !called then runLeavePhase else next.1.2) := by
  split
  · rename_i leave
    have eq : next.1 = (last, 1) := eq_of_beq (Bool.and_eq_true_iff.mp leave).1
    rw [eq]
    exact goes_own others (by unfold Quiet; decide)
  · exact goes

theorem run_onward (formed : SitesFormed c) (follow : SitesFollow c) {s : SourceSite} (site : c.siteAt pt = some s)
    (good : c.Good pt) (form : s.form = .run) :
    RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good)
      (siteRow c.base.params c.base.source s pt act) := by
  have L := launching site good
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  obtain ⟨⟨fnEq, first⟩, _⟩ := at_
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  have fn' : c.base.source.fn? pt.fn = some f := by
    rw [← fnEq]
    exact fn
  have members := member_owed formed follow hs form fn
  simp only [form] at sound
  obtain ⟨ms, launch, each⟩ := mapM_ok_each (sound.2.2.1 pt.inside act pt.refs)
  -- No join point stands at the run's first statement.
  have joins : pt.phase ≠ 5 ∧ pt.phase ≠ 6 := by
    refine no_join (L.steady.2.2 f fn') fun t at' => ?_
    have at' : stmtAt f.body pt.pos = some t := at'
    have zero : s.member 0 = pt.pos := by
      rw [← first] at at' ⊢
      exact (snoc_of_statement at').1.symm
    obtain ⟨⟨t', there, other⟩, _⟩ := members 0 (by have := sound.1; omega)
    rw [zero, at'] at there
    cases there
    exact other
  simp only [siteRow, fn, form, launch]
  split
  rotate_left
  · exact readRefs_finishes _ (fun refs => .finish _ (relaunch_onward L (run_strict site good form) refs (relaunch_site site form refs))) _ _
  split
  · exact .outside _
  · rename_i last target found
    obtain ⟨p, end_, eq⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨a, next, eq⟩ := Option.map_eq_some_iff.1 eq
    cases eq
    obtain ⟨j, lt, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? end_)
    obtain ⟨⟨t, there, other⟩, same⟩ := members j (List.mem_range.1 lt)
    have goes : Goes f.body (s.member j) (stmtContinuation posInfo f (s.member j) target).1 := by
      unfold stmtContinuation
      split
      · exact goes_next there other next
      · exact goes_own (others_at there other) (own_quiet (.inl rfl))
    have goes := leave_goes (called := (posInfo f (s.member j)).any fun pi =>
      callStatement c.base.params c.base.source pi.stmt) goes (others_at there other)
    have there : Next c.base.source { pt with caller := none }
        { fn := s.fn, pos := (stmtContinuation posInfo f (s.member j) target).1.1,
          phase := if (stmtContinuation posInfo f (s.member j) target).1 == (s.member j, 1) &&
            !((posInfo f (s.member j)).any fun pi => callStatement c.base.params c.base.source pi.stmt)
              then runLeavePhase else (stmtContinuation posInfo f (s.member j) target).1.2 } := by
      refine ⟨⟨fun k => ?_, fun whole => ?_, fn.trans fn'.symm⟩, rfl, goes.runs.2.2.1, fun f' found => ?_⟩
      · refine Iff.trans (owes_point fn rfl goes.runs.2.2.1)
          (Iff.trans ?_ (owes_point (n := { pt with caller := none }) fn' rfl L.steady.2.1).symm)
        refine and_congr_left fun _ => ?_
        have owed := (goes.owed k.1).trans (same k.1)
        rw [first] at owed
        exact owed.trans (owed_plain joins.1 joins.2).symm
      · obtain ⟨_, _, _, _, _, f', found, starts⟩ := whole
        have found : c.base.source.fn? pt.fn = some f' := found
        rw [fn'] at found
        cases found
        exact ⟨rfl, goes.runs.2.2.1, goes.runs.1, goes.runs.2.1, goes.runs.2.2.2, f, fn, starts⟩
      · have found : c.base.source.fn? s.fn = some f' := found
        rw [fn] at found
        cases found
        exact goes.fits
    have back := back_onward L there
    refine .finish _ ⟨⟨fun e he => ?_, back.1⟩, fun e he => ?_, back.2⟩
    · obtain ⟨p, _, made⟩ := each e he
      obtain ⟨pi, _, ⟨_, _, entry⟩ | entry⟩ := siteMember_entry made
      · rw [entry]
        exact (inside_clear (pt := s.entry act p) (Option.some_ne_none _)).1
      · rw [entry]
        exact (inside_clear (next_starter _ _)).1
    · obtain ⟨p, hp, made⟩ := each e he
      have run := inRun_of hs form hp
      obtain ⟨pi, info, ⟨called, moves, entry⟩ | entry⟩ := siteMember_entry made
      · rw [entry]
        refine ⟨.inl rfl, ?_⟩
        show (c.inRun s.fn p && _) = true
        rw [run]
        simp only [SourceSite.entry, fn, Option.bind_some, info, Option.any_some, called, moves,
          Option.isNone_none, Bool.and_self]
      · rw [entry]
        refine next_good ?_ (fresh_of_steady ⟨rfl, ?_, fun _ _ => .begin (.inl rfl)⟩) rfl
        · show (c.inRun s.fn p || _) = true
          rw [run, Bool.true_or]
        · show (0 : Nat) ≠ 10
          decide

theorem loop_onward (formed : SitesFormed c) {s : SourceSite} (site : c.siteAt pt = some s) (good : c.Good pt)
    (form : s.form ≠ .run) :
    RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good)
      (siteRow c.base.params c.base.source s pt act) := by
  have L := launching site good
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  obtain ⟨⟨fnEq, first⟩, _⟩ := at_
  obtain ⟨f, fn, _, sound⟩ := formed s hs
  have sound : ∃ pi, posInfo f s.first = some pi ∧ pi.stmt.prod = "for_stmt" ∧
      (enterWith f.body s.first 0).isSome = true := by
    cases kind : s.form with
    | run => exact absurd kind form
    | loop | certified =>
      simp only [kind] at sound
      exact sound
  obtain ⟨_, _, _, body⟩ := sound
  obtain ⟨⟨entered, passed⟩, into⟩ := Option.isSome_iff_exists.mp body
  have isLoop : c.isLoop s.fn s.first = true := List.any_eq_true.mpr ⟨s, hs, by simp [form]⟩
  have fn' : c.base.source.fn? pt.fn = some f := by
    rw [← fnEq]
    exact fn
  obtain ⟨t, at', other⟩ := loop_statement formed isLoop fn
  have here : stmtAt f.body pt.pos = some t := by
    rw [← first]
    exact at'
  have C := stands_at L.steady fn' here
  obtain ⟨five, six⟩ := no_join C.fits (others_at here other)
  have inner := goes_enter at' into
  have back := back_onward L (n := { fn := s.fn, pos := s.first, phase := loopLaunchPhase })
    (C.next five six fn rfl (by
      show Goes f.body pt.pos (s.first, loopLaunchPhase)
      rw [first]
      exact goes_own (others_at here other) launch_quiet))
  have region : ∀ pi, c.hasMember (loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))) = true := by
    intro pi
    unfold SiteCode.hasMember loopMember
    rw [Bool.or_eq_true]
    right
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, beq_self_eq_true, Bool.true_and,
      List.dropLast_concat]
    exact isLoop
  have row : RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good)
      (match posInfo f s.first, enterWith f.body s.first 0, pt.caller with
        | some pi, some (first, _), some (.launch (some (lower, upper)) _ _) =>
          let w := loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))
          .finish (.overlap ((List.range (upper - lower).toNat).map fun (k : Nat) =>
              (w.next { fn := s.fn, pos := first.1, phase := first.2 },
                (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lower + k))) :: (w.inputs ++ pt.refs)))
            (s.launchCells c.base.params c.base.source pt act)
            (backTo pt.inside { fn := s.fn, pos := s.first, phase := loopLaunchPhase }))
        | _, _, _ => .outside whyNormalExit) := by
    split
    · rename_i into' _
      rw [into] at into'
      cases into'
      refine .finish _ ⟨⟨fun e he => ?_, back.1⟩, fun e he => ?_, back.2⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact (inside_clear (next_starter _ _)).1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        refine next_good (region _) (fresh_of_steady ⟨rfl, inner.runs.2.2.1, fun f' found => ?_⟩) rfl
        have found : c.base.source.fn? s.fn = some f' := found
        rw [fn] at found
        cases found
        exact inner.fits
    · exact .outside _
  cases kind : s.form with
  | run => exact absurd kind form
  | loop | certified =>
    simp only [siteRow, fn, kind]
    exact row

/-! ## The rows of the code -/

/-- Each row of an accepted source's code changes what is owed a join as its
control says, and goes on at points of the source, of a member or of a launch. -/
theorem rowAt_onward (accepts : sourceRejections c.base.params c.base.source ty = []) (formed : SitesFormed c)
    (follow : SitesFollow c) (texts : ReaderTexts c.base.params c.base.source) (good : c.Good pt) :
    RowFinishes (fun ctl => (siteOwing c.base.source).Keeps pt act ctl ∧ ctl.Onto c.Good) (Code.rowAt c pt act) := by
  show RowFinishes _ (c.rowAt pt act)
  cases site : c.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site]
    by_cases form : s.form = .run
    · exact run_onward formed follow site good form
    · exact loop_onward formed site good form
  | none =>
    have whole := good
    unfold SiteCode.Good at good
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role]
      exact (plain_onward accepts formed follow texts (good_steady whole role)).mono
        fun _ h => ⟨h.1, onto_mono (fun _ => good_of_fresh) h.2⟩
    | some r =>
      cases r with
      | call a =>
        simp only [role] at good
        have run := (Bool.and_eq_true_iff.mp good.2).1
        have here : pt.starter.caller ≠ none := by
          unfold SourcePt.starter
          rw [role]
          show pt.caller ≠ none
          rw [role]
          exact Option.some_ne_none _
        simp only [SiteCode.rowAt, site, role, run, ↓reduceIte]
        rcases good.1 with entry | returned
        · have on : pt.returnsMember = false := by
            simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
          have zero : (pt.phase == 0) = true := by rw [entry]; decide
          simp only [on, zero, Bool.false_eq_true, ↓reduceIte]
          exact memberCall_onward role good.2
        · simp only [returned, ↓reduceIte]
          exact .finish _ ⟨inside_clear here, trivial⟩
      | member w =>
        simp only [role] at good
        simp only [SiteCode.rowAt, site, role, good.1, ↓reduceIte]
        split
        · exact w.handBack_finishes act ⟨inside_clear (member_starter role), trivial⟩
        · rename_i on
          obtain ⟨steady, inside⟩ := good.2 (by simpa using on)
          exact member_onward accepts formed follow texts role steady inside
      | launch _ _ _ =>
        simp only [role] at good
        rw [site] at good
        exact absurd good.1 (by simp)

theorem entry_kept : c.Good (Code.entry c) ∧ (siteOwing c.base.source).Clear (Code.entry c) := by
  have kept : Steady c.base.source c.base.source.entryPt ∧
      (sourceOwing c.base.source).Clear c.base.source.entryPt := by
    unfold Source.entryPt
    cases main : c.base.source.fn? "main" with
    | none =>
      refine ⟨⟨rfl, by show (0 : Nat) ≠ 10; decide, fun f found => ?_⟩, ?_⟩
      · have found : c.base.source.fn? "main" = some f := found
        rw [main] at found
        cases found
      · rintro k ⟨_, _, f, found, _⟩
        have found : c.base.source.fn? "main" = some f := found
        rw [main] at found
        cases found
    | some f =>
      exact ⟨entry_steady (ps := (entryWith f).2) rfl, entry_clear (ps := (entryWith f).2) (fn_self main) rfl⟩
  refine ⟨good_of_steady kept.1, fun k => ?_⟩
  show ¬ (siteOwing c.base.source).owes c.base.source.entryPt k
  rw [owes_plain kept.1.1]
  exact kept.2 k

theorem kept {c : Started SiteCode} (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source) :
    (siteOwing c.code.base.source).Kept c c.code.Good :=
  ⟨(entry_kept (c := c.code)).2, fun _ _ good =>
    (rowAt_onward (c := c.code) accepts formed follow texts good).mono fun _ h => h.1⟩

/-- A point's phase fits the statement its row carries out, so a join point's
row finds the start it joins; and acceptance leaves no start of a host
function, which takes a reference where it waits, and no self-tail call inside
an atomic block; and where the rows read which states settle once as the
judgment does, no atomic statement on two that may change more than once
[WAIT-3, SHARE-2]. -/
theorem rows_stand (accepts : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source)
    (once : ty.SettlesAsRows c.base.params c.base.source) (steady : Steady c.base.source pt) {f : SourceFn}
    {pi : PosInfo} {s : Tree} (fn : c.base.source.fn? pt.fn = some f) (info : posInfo f pt.pos = some pi)
    (rows : s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) :
    RowStands c.base.params c.base.source f pt s := by
  have fits : Fits f.body pt.pos pt.phase := steady.2.2 f fn
  obtain ⟨t, at', stmt⟩ : ∃ t, stmtAt f.body pt.pos = some t ∧ pi.stmt = t.stmt := by
    unfold posInfo at info
    obtain ⟨t, at', eq⟩ := Option.map_eq_some_iff.1 info
    exact ⟨t, at', by rw [← eq]⟩
  have carried : SourceStarts.Carries pi.scope t.stmt s := by
    rw [stmt] at rows
    exact rows
  have hf : f ∈ c.base.source.fns := List.mem_of_find?_eq_some fn
  have name : f.name = pt.fn := by simpa using List.find?_some fn
  refine ⟨fun h => ?_, fun h => (fits.whole h).1, ?_, ?_, ?_⟩
  · obtain ⟨t', ⟨x, ck⟩, there, start⟩ := fits.joins h
    rw [at'] at there
    cases there
    obtain ⟨a, y, b, d, ck', shape, _, form, _, marked⟩ := carried_binding carried start
    have there := stmtAt_snoc pt.pos.dropLast f.body (pt.pos.getLast?.getD 0) (statement_even at')
    rw [← (snoc_of_statement at').1, at'] at there
    obtain ⟨ss, block, _⟩ := Option.bind_eq_some_iff.1 there.symm
    refine ⟨?_, by rw [block]; rfl⟩
    rw [shape] at form ⊢
    rw [SourceStarts.letCall_binding form marked]
    rfl
  · intro e target as here given fn' writes ends kind
    obtain ⟨ck, g, call, callee, at_⟩ := SourceStarts.instanceOf_marked given
    have startable : SourceStarts.Startable c.base.params c.base.source f.name (.node "call" ck) := by
      rcases here with ⟨prod, rhs, right, expr⟩ | ⟨prod, d, rest, kids, rfl⟩
      · exact (SourceStarts.let_start accepts hf at' carried prod right expr call).2
      · exact SourceStarts.whole_startable accepts hf at' carried prod kids call
    rcases startable with ⟨g', gf, names, _⟩ | ⟨g', target', _, same, waits, refs⟩
    · rw [callee] at names
      cases names
    · rw [name, at_] at same
      cases same
      obtain ⟨tok, from'⟩ := instanceOf?_target given
      exact texts.host _ _ _ _ _ _ from' kind waits refs
  · intro prod e as one tail around
    rw [SourceTails.tail_outside accepts (fn_self fn) at' carried prod one tail] at around
    cases around
  · intro kind ph
    rcases rows with rfl | ⟨m, moves, rfl⟩
    · have one := SourceTails.changing_one accepts hf at' (by rw [← stmt]; exact kind)
      rw [name, ← stmt] at one
      exact SourceTails.objects_one once one
    · exact absurd kind (partMove_not_atomic moves)

/-- The statement a point of an execution stands at, outside any member or in
one it has not left, stands as an accepted source's does. -/
theorem good_stands (accepts : sourceRejections c.base.params c.base.source ty = [])
    (texts : ReaderTexts c.base.params c.base.source)
    (once : ty.SettlesAsRows c.base.params c.base.source) (good : c.Good pt)
    (here : pt.caller = none ∨ (∃ w, pt.caller = some (.member w)) ∧ pt.phase ≠ memberReturnPhase) (f : SourceFn)
    (pi : PosInfo) (s : Tree) (fn : c.base.source.fn? pt.fn = some f) (info : posInfo f pt.pos = some pi)
    (rows : s = pi.stmt ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧ s = m.stmt) :
    RowStands c.base.params c.base.source f { pt with caller := none } s := by
  refine rows_stand (pt := { pt with caller := none }) accepts texts once ?_ fn info rows
  rcases here with plain | ⟨⟨w, role⟩, on⟩
  · rw [plain_self plain]
    exact good_steady good plain
  · unfold SiteCode.Good at good
    simp only [role] at good
    exact (good.2 on).1

end SourceJoins

open SourceJoins

variable {c : Started SiteCode}

theorem siteCode_rowsSettle (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) :
    RowsSettle c c.code.Good :=
  ⟨(entry_kept (c := c.code)).1, fun _ act good => settles_onto
    (SiteCode.rowAt_ends (c := c.code) formed texts good.placed (good_stands (c := c.code) accepts texts once good) act)
    ((rowAt_onward (c := c.code) accepts formed follow texts good).mono fun _ h => h.2)⟩

variable {env : Env} {m : Machine SourcePt} {s : StrandId} {why : String}

/-- Each reason a strand of an execution of an accepted source's code is stuck
for has an owner, and is none of those the code excludes, where the strand is
no member that waits. -/
theorem siteCode_stops (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (reach : Reaches c env (Machine.start c) m) (free : ¬ MemberWaits c m s)
    (h : stepStrand c env m s = .stop (.stuck why)) : Fine why :=
  SourceStops.fine (siteCode_rowsSettle accepts formed follow texts once) reach free h

private theorem contextReasons (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (reach : Reaches c env (Machine.start c) m) (h : stepStrand c env m s = .stop (.stuck why))
    (owner : stuckOwner why = some .contexts) :
    (MemberWaits c m s ∧ why = whyMemberHost) ∨ why ∈ statementStops ∨ why ∈ guardStops ∨ why ∈ reduceStops := by
  have settle := siteCode_rowsSettle accepts formed follow texts once
  rcases SourceStops.stopped settle reach h with fine | stop
  · have text := context_text owner
    simp only [contextTexts, List.mem_append] at text
    have own : why ∉ machineStops := fine.2
    simp only [machineStops, List.mem_append, not_or] at own
    rcases text with (((code | join) | statement) | guard) | reduce
    · exact absurd code fine.1.2
    · exact absurd join own.2.1
    · exact absurd statement own.1.1
    · exact absurd guard own.1.2
    · exact absurd reduce own.2.2
  · exact Owing.joined (kept accepts formed follow texts) settle reach stop

/-- A strand of an execution of an accepted source's code stuck for a reason of
chapter 12's is so for one of an atomic statement's beginning, of its guard or
of a site's reduction, where it is no member that waits. -/
theorem siteCode_contextStops (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source)
    (reach : Reaches c env (Machine.start c) m) (free : ¬ MemberWaits c m s)
    (h : stepStrand c env m s = .stop (.stuck why)) (owner : stuckOwner why = some .contexts) :
    why ∈ statementStops ∨ why ∈ guardStops ∨ why ∈ reduceStops :=
  (contextReasons accepts formed follow texts once reach h owner).resolve_left fun member => free member.1

/-- WAIT-3: each context an accepted source starts is joined where the rows
say, before its activation leaves, and has a result for the binding that waits
for one; and no statement starts a host function. -/
theorem siteCode_joinsDefined (accepts : sourceRejections c.code.base.params c.code.base.source ty = [])
    (formed : SitesFormed c.code) (follow : SitesFollow c.code)
    (texts : ReaderTexts c.code.base.params c.code.base.source)
    (once : ty.SettlesAsRows c.code.base.params c.code.base.source) :
    JoinsAreDefined c env := by
  intro _ m s why reach stuck join
  have owner : ∀ w ∈ joinStops, stuckOwner w = some .contexts := by decide +kernel
  have apart : ∀ w ∈ joinStops, w ≠ whyMemberHost ∧ w ∉ statementStops ∧ w ∉ guardStops ∧
      w ∉ reduceStops := by decide +kernel
  rcases contextReasons accepts formed follow texts once reach stuck (owner why join) with ⟨_, member⟩ | statement |
    guard | reduce
  · exact (apart why join).1 member
  · exact (apart why join).2.1 statement
  · exact (apart why join).2.2.1 guard
  · exact (apart why join).2.2.2 reduce

end Kernel
