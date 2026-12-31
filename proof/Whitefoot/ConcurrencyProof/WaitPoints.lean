module

public import Whitefoot.ConcurrencyProof.WaitSilent
public import Whitefoot.ConcurrencyProof.WaitFrames

/-! # A wait flag for each frame point

Ordinary activations use the function declaration. A member uses only
the reasons in its own region, including when the member is reading
references for a nested launch. -/

@[expose] public section


namespace Kernel.WaitPoints

open WaitCalls SourceJoins OwedRows

variable {c : SiteCode} {p q : SourcePt} {w : MemberAt} {act : ActId} {ty : SourceTyping}
  {ctl : Control SourcePt} {Q : Type}

structure Checks (c : SiteCode) (ty : SourceTyping) : Prop where
  accepts : sourceRejections c.base.params c.base.source ty = []
  formed : SitesFormed c
  texts : ReaderTexts c.base.params c.base.source
  stay : MembersStayInRegion c
  calls : CallsDeclareWaits c.base.params c.base.source = true

def Region (c : SiteCode) (fn : String) (region : SPos) : Prop :=
  ∃ f, c.base.source.fn? fn = some f ∧ ∃ pos, region <+: pos ∧ Reason c.base.params c.base.source f pos

def At (c : SiteCode) (fn : String) : Option MemberAt → Prop
  | none => (c.base.source.fn? fn).any (·.waits) = true
  | some w => Region c w.fn w.region

def Flag (c : SiteCode) (p : SourcePt) : Prop :=
  match p.caller with
  | some (.call _) => Region c p.fn p.pos
  | _ => At c p.fn p.inside

def Flows (c : SiteCode) (p : SourcePt) (ctl : Control SourcePt) : Prop :=
  ¬ Flag c p → ctl.waits ≠ true ∧ ctl.Onto (fun q => ¬ Flag c q)

def Indexed (c : SiteCode) (v : SiteView Q) (ctl : Control SourcePt) : Prop :=
  ∀ es cs q, ctl = .overlap es cs q → ∀ (i : Nat) e, es[i]? = some e →
    Flag c e.1 → (v.member i).mayWait = true

theorem unmarked (h : Unmarked c.base.source q) : ¬ Flag c q := by
  simp only [Flag, SourcePt.inside, h.1]
  exact h.2

theorem plain_flag (role : p.caller = none) :
    Flag c p ↔ (c.base.source.fn? p.fn).any (·.waits) = true := by
  simp only [Flag, SourcePt.inside, role, At]

theorem member_flag (role : p.caller = some (.member w)) : Flag c p ↔ Region c w.fn w.region := by
  simp only [Flag, SourcePt.inside, role, At]

theorem next_flag : Flag c (w.next q) ↔ Region c w.fn w.region := by
  unfold MemberAt.next
  split
  · split <;> rfl
  · rfl

private theorem silent_flow (role : p.caller = none) (no : ¬ Flag c p)
    (kept : (siteOwing c.base.source).Keeps p act ctl) (onto : ctl.Onto (Fresh c))
    (silent : Silent c.base.source ctl) :
    ctl.waits ≠ true ∧ ctl.Onto (fun q => ¬ Flag c q) := by
  have next : ∀ {n}, (siteOwing c.base.source).Same p n → Fresh c n → ¬ Flag c n := by
    intro n same fresh
    have near : c.base.source.fn? n.fn = c.base.source.fn? p.fn := same.2.2
    have quiet : (c.base.source.fn? n.fn).any (·.waits) ≠ true := by
      rw [near]
      exact fun h => no ((plain_flag role).2 h)
    rcases fresh.1 with none | ⟨_, _, launch, _⟩
    · exact unmarked ⟨none, quiet⟩
    · simp only [Flag, SourcePt.inside, launch]
      exact quiet
  cases ctl with
  | goto _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicEnd _ =>
    exact ⟨(fun h => nomatch h), next kept onto⟩
  | host _ _ _ _ _ _ => exact ⟨silent, next kept onto⟩
  | call _ _ _ _ => exact ⟨(fun h => nomatch h), unmarked silent, next kept.2 onto.2⟩
  | tail _ _ _ => exact ⟨(fun h => nomatch h), unmarked silent⟩
  | ret _ => exact ⟨(fun h => nomatch h), trivial⟩
  | _ => exact False.elim silent

theorem plain (h : Checks c ty) (role : p.caller = none) (steady : Steady c.base.source p) :
    RowFinishes (Flows c p) (c.plainRow p act) := by
  by_cases flag : Flag c p
  · exact (plain_onward (act := act) h.accepts h.formed (sitesFollow_of_formed h.formed)
      h.texts steady).mono fun _ _ no => (no flag).elim
  have quiet : ∀ f, c.base.source.fn? p.fn = some f → f.waits ≠ true := by
    intro f fn wait
    apply flag
    apply (plain_flag role).2
    rw [fn]
    exact wait
  have silent := silent_plain (act := act) h.calls h.texts steady
    (fun _ fn why => quiet _ fn (why.declared h.calls h.accepts (List.mem_of_find?_eq_some fn)))
    (fun _ fn _ _ _ => ⟨quiet _ fn, fun whole => quiet _ fn
      (whole_declared h.calls h.accepts (List.mem_of_find?_eq_some fn) whole)⟩)
  have kept := plain_onward (act := act) h.accepts h.formed (sitesFollow_of_formed h.formed) h.texts steady
  exact (finishes_and kept silent).mono fun _ both no => silent_flow role no both.1.1 both.1.2 both.2

private theorem member_flow (role : p.caller = some (.member w)) (no : ¬ Flag c p)
    (silent : Silent c.base.source ctl) :
    (w.control act ctl).waits ≠ true ∧ (w.control act ctl).Onto (fun q => ¬ Flag c q) := by
  have next : ∀ q, ¬ Flag c (w.next q) := fun _ flag => no ((member_flag role).2 (next_flag.mp flag))
  cases ctl with
  | goto _ | create _ _ _ _ _ | share _ _ _ | scopeExit _ _ _ | atomicEnd _ =>
    exact ⟨(fun h => nomatch h), next _⟩
  | host _ _ _ _ _ _ => exact ⟨silent, next _⟩
  | call _ _ _ _ => exact ⟨(fun h => nomatch h), unmarked silent, next _⟩
  | tail _ _ _ => exact ⟨(fun h => nomatch h), unmarked silent⟩
  | ret _ => exact ⟨(fun h => nomatch h), trivial⟩
  | _ => exact False.elim silent

theorem member (h : Checks c ty) (role : p.caller = some (.member w))
    (steady : Steady c.base.source { p with caller := none }) (inside : c.InMember w p) :
    RowFinishes (Flows c p) (w.row act (c.marking.plainRow { p with caller := none } act)) := by
  obtain ⟨hw, near, within⟩ := inside
  by_cases flag : Flag c p
  · exact (member_onward h.accepts h.formed (sitesFollow_of_formed h.formed) h.texts role steady
      ⟨hw, near, within⟩).mono fun _ _ no => (no flag).elim
  have silent := silent_plain (act := act) (c := c.marking) (p := { p with caller := none })
    h.calls (RowReasons.marking_texts h.texts) steady
    (fun f fn why => flag ((member_flag role).2 ⟨f, near.symm.trans fn, p.pos, within, why⟩))
    (fun _ fn _ at' returns => (no_member_return h.stay hw (near.symm.trans fn) within at' returns).elim)
  exact w.row_finishes act (fun _ s no => member_flow role no s) silent


theorem call_flag {a : ActId} (role : p.caller = some (.call a)) : Flag c p ↔ Region c p.fn p.pos := by
  simp only [Flag, role]

theorem call (h : Checks c ty) {a : ActId} (role : p.caller = some (.call a)) :
    RowFinishes (Flows c p) (memberCallRow c.base.params c.base.source p a) := by
  unfold memberCallRow
  split
  · exact .outside _
  · rename_i pi info
    obtain ⟨f, fn, piAt⟩ := Option.bind_eq_some_iff.mp info
    unfold posInfo at piAt
    obtain ⟨s, at', eq⟩ := Option.map_eq_some_iff.mp piAt
    have st : pi.stmt = s.stmt := by rw [← eq]
    split
    · rename_i kind
      split
      · exact .outside _
      · split
        · rename_i g args callee
          obtain ⟨k, head, found⟩ := Option.bind_eq_some_iff.mp callee
          obtain ⟨rest, kids⟩ := List.head?_eq_some_iff.mp head
          have row : DescribeProof.RowCall s.stmt (.node "expr" [k]) :=
            .alone (by rw [← st]; exact eq_of_beq kind) (by rw [← st]; exact kids)
          have own : Occurs s (.node "expr" [k]) := by
            intro ck shape
            exact DescribeProof.EntryCalls.rowCall_own (scope := []) (.inl rfl) row shape
          refine callRow_ends_at fun e ps values r entry resumed => ?_
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp resumed
          have why := entry_reason h.texts at' own
            (DescribeProof.enters_call (entry := e) (args := values) found (by rw [entryOf, entry]))
          intro no
          refine ⟨(fun h => nomatch h), ?_, fun back => no ((call_flag role).2 back)⟩
          exact unmarked ⟨why.1, fun wait => no ((call_flag role).2
            ⟨f, fn, p.pos, List.prefix_refl _, why.2.2 (.inr wait)⟩)⟩
        · exact .outside _
    · exact .outside _

theorem ordinary (h : Checks c ty) (good : c.Good p) (site : c.siteAt p = none) :
    RowFinishes (Flows c p) (Code.rowAt c p act) := by
  show RowFinishes _ (c.rowAt p act)
  have ret : Flows c p (.ret []) := fun _ => ⟨(fun h => nomatch h), trivial⟩
  unfold SiteCode.Good at good
  cases role : p.caller with
  | none =>
    simp only [SiteCode.rowAt, site, role]
    simp only [role] at good
    exact plain h role good
  | some r =>
    cases r with
    | call a =>
      simp only [role] at good
      have run := (Bool.and_eq_true_iff.mp good.2).1
      simp only [SiteCode.rowAt, site, role, run, ↓reduceIte]
      rcases good.1 with entry | returned
      · have on : p.returnsMember = false := by
          simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
        simp only [on, entry, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact call h role
      · simp only [returned, ↓reduceIte]
        exact .finish _ ret
    | member w =>
      simp only [role] at good
      simp only [SiteCode.rowAt, site, role, good.1, ↓reduceIte]
      split
      · exact w.handBack_finishes act ret
      · rename_i on
        obtain ⟨steady, inside⟩ := good.2 (by simpa using on)
        exact member h role steady inside
    | launch _ _ _ =>
      simp only [role] at good
      rw [site] at good
      exact absurd good.1 (by simp)

theorem ordinary_indexed (site : c.siteAt p = none) (v : SiteView Q) :
    RowFinishes (Indexed c v) (Code.rowAt c p act) := by
  rcases c.rowAt_straight p act with straight | ⟨s, at', _⟩
  · refine straight.mono fun ctl h es cs q eq => ?_
    subst ctl
    exact False.elim h
  · rw [site] at at'
    cases at'

end Kernel.WaitPoints
